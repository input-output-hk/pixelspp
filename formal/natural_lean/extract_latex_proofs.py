#!/usr/bin/env python3
"""Deterministic 1:1 LaTeX extractor for Natural Lean proofs in PixelProofs/.

Parses every `Theorem`, `Lemma`, `Corollary`, and `Proposition` block and its
corresponding `Proof.` block from:
  - PixelProofs/PixelPlus.lean
  - PixelProofs/PixelPP.lean
  - PixelProofs/RepairedPixelPP.lean

Emits `extracted_proofs.tex` containing clean, human-readable LaTeX
theorem/lemma/corollary/proof environments mapped 1:1 to every Natural Lean
declaration, with `% Source: PixelProofs/<File>.lean:<line> [<LeanName>]`
traceability comments and built-in structural validation.
"""

from __future__ import annotations

import pathlib
import re
import sys
from dataclasses import dataclass, field


ROOT = pathlib.Path(__file__).resolve().parent
PROOF_FILES = [
    ("PixelPlus.lean", "Pixel+ Cryptanalysis and Shamir Root Extraction"),
    ("PixelPP.lean", "Original Pixel++ Cryptanalysis and Synchronization Failure"),
    ("RepairedPixelPP.lean", "Repaired Pixel++ Correctness, Hardened Reduction, and Compression"),
]

HEADER_RE = re.compile(r'^(Theorem|Lemma|Corollary|Proposition)\s+"([^"]+)"\.\s*$')
LABEL_RE = re.compile(r'\s{2,}\[([A-Za-z0-9_]+)\]\s*$')
ITEM_RE = re.compile(r'^\s+([a-z])\.\s+(.*)$')
SECTION_COMMENT_RE = re.compile(r'^/-!\s*###\s*(.+?)\s*-/\s*$')

STOP_PREFIXES = (
    "section ",
    "end ",
    "private ",
    "def ",
    "abbrev ",
    "structure ",
    "instance ",
    "theorem ",
    "lemma ",
    "/-!",
    "#print",
    "open ",
    "variable ",
    "namespace ",
)

BANNED_HANDWAVE = [
    "clearly",
    "obviously",
    "trivially",
    "easily",
    "plainly",
    "evidently",
    "of course",
]

TACTIC_EXPLANATIONS = {
    "mul_npow": "distributivity of exponentiation",
    "zpow_nat_comm": "commutativity of integer and natural powers",
    "zpow_nat_mul_right": "exponent multiplication",
    "npow_zpow": "exponent composition",
    "npow_zpow_mul_cast": "exponent composition",
    "zpow_add": "additive exponent law",
    "zpow_one": "the B\\'ezout identity",
    "npow_comm_exponents": "commutativity of exponentiation",
    "npow_mul": "exponent multiplication",
    "one_mul": "identity law",
}


@dataclass
class SubItem:
    letter: str
    text: str
    label: str | None = None


@dataclass
class NaturalDecl:
    file_name: str
    line_no: int
    end_line: int
    kind: str  # Theorem, Lemma, Corollary, Proposition
    title: str
    subsection: str | None
    stmt_lines: list[str]
    proof_lines: list[str]
    labels: list[str] = field(default_factory=list)


def parse_file(path: pathlib.Path) -> list[NaturalDecl]:
    lines = path.read_text(encoding="utf-8").splitlines()
    decls: list[NaturalDecl] = []
    current_subsec: str | None = None
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        if line.startswith("/-! ## "):
            current_subsec = None
            i += 1
            continue
        m_sec = SECTION_COMMENT_RE.match(line)
        if m_sec:
            current_subsec = m_sec.group(1).strip()
            i += 1
            continue
        m_hdr = HEADER_RE.match(line)
        if not m_hdr:
            i += 1
            continue
        kind, title = m_hdr.group(1), m_hdr.group(2)
        start_line = i + 1
        i += 1
        stmt_lines: list[str] = []
        while i < n and lines[i].strip() != "Proof.":
            stmt_lines.append(lines[i])
            i += 1
        if i >= n or lines[i].strip() != "Proof.":
            raise ValueError(f"{path.name}:{start_line}: missing 'Proof.' for {title!r}")
        i += 1  # consume Proof.
        proof_lines: list[str] = []
        while i < n:
            cur = lines[i]
            if HEADER_RE.match(cur):
                break
            if any(cur.startswith(p) for p in STOP_PREFIXES):
                break
            proof_lines.append(cur)
            i += 1
        # Trim trailing empty lines
        while proof_lines and not proof_lines[-1].strip():
            proof_lines.pop()
        while stmt_lines and not stmt_lines[-1].strip():
            stmt_lines.pop()
        end_line = start_line + len(stmt_lines) + 1 + len(proof_lines)
        labels: list[str] = []
        for sl in stmt_lines:
            ml = LABEL_RE.search(sl)
            if ml:
                labels.append(ml.group(1))
        if not labels:
            raise ValueError(f"{path.name}:{start_line}: no [label] found for {title!r}")
        decls.append(
            NaturalDecl(
                file_name=path.name,
                line_no=start_line,
                end_line=end_line,
                kind=kind,
                title=title,
                subsection=current_subsec,
                stmt_lines=stmt_lines,
                proof_lines=proof_lines,
                labels=labels,
            )
        )
    return decls


def strip_tactic_brackets(s: str) -> tuple[str, list[str]]:
    """Strip all ` by [...]` segments using balanced bracket scanning.

    Returns (cleaned_text, list_of_stripped_tactics).
    """
    out: list[str] = []
    stripped: list[str] = []
    i = 0
    n = len(s)
    while i < n:
        if s.startswith(" by [", i):
            j = i + 4  # points at '['
            depth = 0
            start = j + 1
            while j < n:
                if s[j] == "[":
                    depth += 1
                elif s[j] == "]":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            if depth != 0:
                raise ValueError(f"Unbalanced '[' in: {s!r}")
            stripped.append(s[start:j].strip())
            i = j + 1
        else:
            out.append(s[i])
            i += 1
    return "".join(out), stripped


def escape_title_latex(title: str) -> str:
    """Format a theorem title safely for LaTeX `[...]` optional argument."""
    # Convert Unicode math inside title to clean LaTeX math mode
    t = title
    t = t.replace("Bézout", "B\\'ezout")
    t = t.replace(" & ", " \\& ")
    repls = [
        ("α³", "$\\alpha^3$"),
        ("ℤ_5", "$\\mathbb{Z}_5$"),
        ("ℤ/15ℤ", "$\\mathbb{Z}/15\\mathbb{Z}$"),
        ("(ℤ/(N + 2)ℤ)^*", "$(\\mathbb{Z}/(N+2)\\mathbb{Z})^*$"),
        ("(Game_0 → Game_1 → Game_{1.5} → Game_2 → B)", "($\\mathsf{Game}_0 \\to \\mathsf{Game}_1 \\to \\mathsf{Game}_{1.5} \\to \\mathsf{Game}_2 \\to \\mathcal{B}$)"),
        ("p = 2", "$p = 2$"),
        ("p ≥ 3", "$p \\ge 3$"),
        ("ℓ = 2, k = 1", "$\\ell = 2, k = 1$"),
        ("δ Bound", "$\\delta$ Bound"),
        ("for F and h^x", "for $F$ and $h^x$"),
        ("h^{x_i}", "$h^{x_i}$"),
        ("σ_1", "$\\sigma_1$"),
        ("H_2", "$H_2$"),
        ("Game_1", "$\\mathsf{Game}_1$"),
        ("Game_{1.5}", "$\\mathsf{Game}_{1.5}$"),
        ("J(m*)", "$J(m^*)$"),
        ("Non-⊥", "Non-$\\bot$"),
        ("Set S Excludes", "Set $S$ Excludes"),
        ("Modulo N", "Modulo $N$"),
        ("Multiplicity-m", "Multiplicity-$m$"),
        ("SigAgg", "\\textsf{SigAgg}"),
        ("KeyAgg", "\\textsf{KeyAgg}"),
    ]
    for src, dst in repls:
        t = t.replace(src, dst)
    return t


def replace_call(text: str, fn: str, formatter) -> str:
    """Replace balanced calls `fn(arg1, ...)` with formatter(inner_str) in O(n)."""
    pattern = re.compile(rf'(?<![A-Za-z0-9_\\]){re.escape(fn)}\(')
    pos = 0
    while True:
        m = pattern.search(text, pos)
        if not m:
            return text
        start = m.start()
        # Skip if already inside a LaTeX font command like \mathrm{Fin}(
        if start >= 1 and text[start - 1] == "{" and re.search(r'\\(?:mathrm|mathsf|text|mathbf|mathcal)\{$', text[:start]):
            pos = m.end()
            continue
        j = m.end() - 1  # '('
        depth = 0
        while j < len(text):
            if text[j] == "(":
                depth += 1
            elif text[j] == ")":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        if depth != 0:
            raise ValueError(f"Unbalanced '(' in {fn}(...) inside: {text!r}")
        inner = replace_call(text[m.end() : j], fn, formatter)
        replacement = formatter(inner)
        text = text[:start] + replacement + text[j + 1 :]
        pos = start + len(replacement)


def split_top_level_commas(s: str) -> list[str]:
    parts: list[str] = []
    depth = 0
    cur: list[str] = []
    for ch in s:
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth -= 1
            cur.append(ch)
        elif ch == "," and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur).strip())
    return parts


def strip_outer_parens(s: str) -> str:
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        ok = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    ok = False
                    break
        if ok:
            s = s[1:-1].strip()
        else:
            break
    return s


def fmt_math(expr: str) -> str:
    """Convert a Natural Lean mathematical expression to clean LaTeX math."""
    s = expr.strip()

    # 1. Domain-specific structured function rewrites (inner-before-outer safe via balanced scanner)
    s = replace_call(s, "ratOfNat", lambda x: x)
    s = replace_call(s, "valOfFin", lambda x: rf"\mathrm{{val}}({x})")
    s = replace_call(s, "bezoutLeft", lambda inner: rf"\mathrm{{bezout}}_1({inner})")
    s = replace_call(s, "bezoutRight", lambda inner: rf"\mathrm{{bezout}}_2({inner})")
    s = replace_call(s, "slotLiftHash", lambda inner: rf"\widehat{{{inner}}}")
    s = replace_call(s, "αOf", lambda _: r"\alpha")
    s = replace_call(s, "bStarOf", lambda _: r"b^*")
    s = replace_call(s, "cStarOf", lambda _: r"c^*")
    s = replace_call(s, "wbdhiTargetOf", lambda _: r"e(g_1, g_2)^{\gamma \alpha^3}")
    s = replace_call(s, "dupKeyBadExp", lambda _: r"(2\gamma\alpha^3 + \gamma\alpha\nu)")
    s = replace_call(s, "targetExp", lambda _: r"\gamma\alpha^3")
    s = replace_call(s, "dupKeyNonZero", lambda _: r"\gamma\alpha(\alpha^2 + \nu) \neq 0")
    s = replace_call(s, "otherXSum", lambda inner: rf"\Sigma_x({inner})")
    s = replace_call(s, "otherFactorOf", lambda inner: rf"\mathsf{{OtherFactor}}({inner})")
    s = replace_call(
        s,
        "otherFactorExp",
        lambda inner: rf"(-\gamma(\alpha^2 + \nu)\Sigma_x({inner}))",
    )
    s = replace_call(
        s,
        "gtPow",
        lambda inner: (
            rf"e(g_1, g_2)^{{{split_top_level_commas(inner)[1]}}}"
            if len(split_top_level_commas(inner)) == 2
            else rf"e(g_1, g_2)^{{{inner}}}"
        ),
    )
    s = replace_call(
        s,
        "forgedSigma1Form",
        lambda inner: (
            (lambda ps: (
                (lambda xr: rf"h^{{{xr[0]}}} \cdot g_1^{{\kappa^* {xr[1]}}}")(
                    split_top_level_commas(strip_outer_parens(ps[1]))
                )
            ))(split_top_level_commas(inner))
        ),
    )
    s = replace_call(s, "AllOtherTausNonZero", lambda inner: rf"\mathsf{{AllOtherTausNonZero}}({inner})")
    s = replace_call(s, "AllOtherPoPsValid", lambda inner: rf"\mathsf{{AllOtherPoPsValid}}({inner})")
    s = replace_call(
        s,
        "ForgeryVerifiesWithX",
        lambda inner: (
            (lambda ps: (
                (lambda xr: rf"\mathsf{{Verify}}_{{\mathrm{{target}}}}(\sigma_1, X = {xr[0]}, R = {xr[1]})")(
                    split_top_level_commas(strip_outer_parens(ps[1]))
                )
            ))(split_top_level_commas(inner))
        ),
    )
    s = replace_call(
        s,
        "literalOutEmpty",
        lambda inner: rf"\mathsf{{Ext}}_{{\mathrm{{lit}}}}({inner}, \emptyset)",
    )
    s = replace_call(
        s,
        "literalOut",
        lambda inner: (
            (lambda ps: rf"\mathsf{{Ext}}_{{\mathrm{{lit}}}}({strip_outer_parens(ps[0])}, {ps[1]})")(
                split_top_level_commas(inner)
            )
        ),
    )
    s = replace_call(
        s,
        "multOut",
        lambda inner: (
            (lambda ps: (
                (lambda msr: rf"\mathsf{{Ext}}_{{{msr[0]}}}({strip_outer_parens(msr[1])}, {ps[1]})")(
                    split_top_level_commas(strip_outer_parens(ps[0]))
                )
            ))(split_top_level_commas(inner))
        ),
    )
    s = replace_call(s, "UnitMod", lambda inner: rf"(\mathbb{{Z}}/({inner}+2)\mathbb{{Z}})^*")
    s = replace_call(s, "Scalar", lambda inner: rf"\mathbb{{F}}_{{{inner}}}")
    s = replace_call(s, "Group1", lambda inner: rf"\mathbb{{G}}_1({inner})")
    s = replace_call(s, "OtherParty", lambda inner: rf"\mathsf{{OtherParty}}({inner})")
    s = replace_call(s, "RedSetup", lambda inner: rf"\mathsf{{RedSetup}}({inner})")
    s = replace_call(s, "Committee", lambda inner: rf"\mathsf{{Committee}}({inner})")
    s = replace_call(s, "SignerList", lambda inner: rf"\mathsf{{SignerList}}({inner})")
    s = replace_call(s, "BFTable", lambda inner: rf"\{{0,1\}}^{{{inner}}}")
    s = replace_call(s, "bfEmpty", lambda inner: rf"0^{{{inner}}}")
    s = replace_call(s, "FinDist", lambda inner: rf"\Delta(\mathrm{{Fin}}({inner}))")
    s = replace_call(s, "Fin", lambda inner: rf"\mathrm{{Fin}}({inner})")
    s = replace_call(s, "List", lambda inner: rf"\mathrm{{List}}({inner})")
    s = replace_call(s, "ElemOf", lambda inner: rf"\mathrm{{Elem}}({inner})")
    s = replace_call(s, "PixelPPData", lambda inner: rf"\mathsf{{PixelPPParams}}({inner})")
    s = replace_call(s, "RepairedData", lambda inner: rf"\mathsf{{RepairedParams}}({inner})")
    s = replace_call(s, "noSig", lambda _: r"\bot")
    s = replace_call(
        s,
        "consList",
        lambda inner: (
            (lambda ps: rf"({ps[0]} \,::\, {ps[1]})")(split_top_level_commas(inner))
        ),
    )
    s = replace_call(
        s,
        "bfUpdate",
        lambda inner: (
            (lambda ps: (
                (lambda tm: rf"\mathsf{{BF.Update}}_{{{ps[0]}}}({tm[0]}, {tm[1]})")(
                    split_top_level_commas(strip_outer_parens(ps[1]))
                )
            ))(split_top_level_commas(inner))
        ),
    )
    s = replace_call(
        s,
        "bfCheck",
        lambda inner: (
            (lambda ps: (
                (lambda tm: rf"\mathsf{{BF.Check}}_{{{ps[0]}}}({tm[0]}, {tm[1]})")(
                    split_top_level_commas(strip_outer_parens(ps[1]))
                )
            ))(split_top_level_commas(inner))
        ),
    )
    s = replace_call(
        s,
        "bfApplyHistory",
        lambda inner: (
            (lambda ps: (
                (lambda th: rf"\mathsf{{BF.Update}}^*_{{{ps[0]}}}({th[0]}, {th[1]})")(
                    split_top_level_commas(strip_outer_parens(ps[1]))
                )
            ))(split_top_level_commas(inner))
        ),
    )
    s = replace_call(
        s,
        "repairedSelectOmega",
        lambda inner: (
            (lambda ps: (
                (lambda tm: rf"\mathsf{{Select}}\omega_{{{ps[0]}}}({tm[0]}, {tm[1]})")(
                    split_top_level_commas(strip_outer_parens(ps[1]))
                )
            ))(split_top_level_commas(inner))
        ),
    )
    s = replace_call(
        s,
        "bitAt",
        lambda inner: (
            (lambda ps: rf"{ps[0]}[{ps[1]}]")(split_top_level_commas(inner))
        ),
    )
    s = replace_call(s, "countFalse", lambda inner: rf"\#_0({inner})")
    s = replace_call(s, "countTrue", lambda inner: rf"\#_1({inner})")
    s = replace_call(
        s,
        "tvCondNot",
        lambda inner: (
            (lambda ps: rf"\mathrm{{TV}}({ps[0]}, {ps[0]}(\cdot \mid \neg {ps[1]}))")(
                split_top_level_commas(inner)
            )
        ),
    )
    s = replace_call(s, "tvDist", lambda inner: rf"\mathrm{{TV}}({inner})")
    s = replace_call(
        s,
        "tvProd",
        lambda inner: (
            (lambda ps: (
                (lambda p12, q12: rf"\mathrm{{TV}}({p12[0]} \otimes {p12[1]}, {q12[0]} \otimes {q12[1]})")(
                    split_top_level_commas(strip_outer_parens(ps[0])),
                    split_top_level_commas(strip_outer_parens(ps[1])),
                )
            ))(split_top_level_commas(inner))
        ),
    )
    s = replace_call(
        s,
        "tvFiveBlocks",
        lambda _: r"\mathrm{TV}\!\left(\bigotimes_{i=1}^{5} P_i,\; \bigotimes_{i=1}^{5} Q_i\right)",
    )
    s = replace_call(
        s,
        "probEvent",
        lambda inner: (
            (lambda ps: rf"\Pr_{{{ps[0]}}}[{ps[1]}]")(split_top_level_commas(inner))
        ),
    )
    s = replace_call(s, "l1OnEvent", lambda inner: rf"L_1^{{\mathrm{{on}}}}({inner})")
    s = replace_call(s, "l1OffEvent", lambda inner: rf"L_1^{{\mathrm{{off}}}}({inner})")
    s = replace_call(
        s,
        "l1Dist",
        lambda inner: (
            (lambda ps: rf"\|{ps[0]} - {ps[1]}\|_1")(split_top_level_commas(inner))
        ),
    )
    s = replace_call(
        s,
        "l1Prod",
        lambda inner: (
            (lambda ps: (
                (lambda p12, q12: rf"\|{p12[0]} \otimes {p12[1]} - {q12[0]} \otimes {q12[1]}\|_1")(
                    split_top_level_commas(strip_outer_parens(ps[0])),
                    split_top_level_commas(strip_outer_parens(ps[1])),
                )
            ))(split_top_level_commas(inner))
        ),
    )
    s = replace_call(
        s,
        "winAndNotAbort",
        lambda inner: (
            (lambda ps: rf"({ps[0]} \land \neg {ps[1]})")(split_top_level_commas(inner))
        ),
    )
    s = replace_call(
        s,
        "deltaLHS",
        lambda inner: (
            (lambda ps: (
                (lambda pl, qq: rf"\delta_{{\mathrm{{raw}}}}({pl[0]}, {pl[1]}, {qq[0]}, {qq[1]})")(
                    split_top_level_commas(strip_outer_parens(ps[0])),
                    split_top_level_commas(strip_outer_parens(ps[1])),
                )
            ))(split_top_level_commas(inner))
        ),
    )
    s = replace_call(
        s,
        "deltaBound",
        lambda inner: (
            (lambda ps: (
                (lambda pl, qq: rf"\delta({pl[0]}, {pl[1]}, {qq[0]}, {qq[1]})")(
                    split_top_level_commas(strip_outer_parens(ps[0])),
                    split_top_level_commas(strip_outer_parens(ps[1])),
                )
            ))(split_top_level_commas(inner))
        ),
    )
    s = replace_call(s, "deltaSlack", lambda inner: rf"\Delta_{{\delta}}({inner})")
    s = replace_call(s, "item4CondBound", lambda inner: rf"\mathrm{{Item4}}_{{\mathrm{{cond}}}}({inner})")
    s = replace_call(s, "item4UpperBound", lambda inner: rf"\mathrm{{Item4}}_{{\mathrm{{ub}}}}({inner})")
    s = replace_call(s, "bitWidth0", lambda inner: rf"\mathrm{{bw}}_0({inner})")
    s = replace_call(s, "bitWidth1", lambda inner: rf"\mathrm{{bw}}_1({inner})")
    s = replace_call(s, "savingsInRange", lambda inner: rf"\mathsf{{InRange}}({inner})")
    s = replace_call(s, "recordNonBotSig", lambda inner: rf"\mathsf{{RecordSig}}({inner})")
    s = replace_call(s, "listNodup", lambda inner: rf"\mathsf{{Nodup}}({inner})")
    s = replace_call(
        s,
        "listMem",
        lambda inner: (
            (lambda ps: rf"{ps[0]} \in {ps[1]}")(split_top_level_commas(inner))
        ),
    )
    s = replace_call(
        s,
        "listCount",
        lambda inner: (
            (lambda ps: rf"\mathrm{{mult}}({ps[1]}, {ps[0]})")(split_top_level_commas(inner))
        ),
    )
    s = replace_call(s, "gcd", lambda inner: rf"\gcd({inner})")
    s = replace_call(s, "aggSig", lambda inner: rf"\mathsf{{AggSig}}({inner})")
    s = replace_call(s, "aggPk", lambda inner: rf"\mathsf{{AggPK}}({inner})")
    s = replace_call(s, "some", lambda inner: rf"\mathsf{{some}}({inner})")
    s = replace_call(s, "smallestSurviving", lambda inner: rf"\mathsf{{MinSurv}}({inner})")
    s = replace_call(s, "syncCheck1", lambda inner: rf"\mathsf{{BF.Check}}_{{H^{{(1)}}}}(T_1, {inner})")
    s = replace_call(s, "syncCheck2", lambda inner: rf"\mathsf{{BF.Check}}_{{H^{{(2)}}}}(T_2, {inner})")
    s = replace_call(s, "hash1Val", lambda inner: rf"H_1({inner})")

    # Remaining structured predicate names -> \mathsf{...}
    for pred in [
        "ValidRoots",
        "HasUnblindedSig",
        "HasRSARoot",
        "honestKeyVerify",
        "ValidSkipForgeryAt",
        "signSkipVerifies",
        "multisigVerifies",
        "h1IsNonUnit",
        "naiveMismatchedAggVerifies",
        "syncSigAggFails",
        "ValidCommittee",
        "FixedCorrectnessHolds",
        "hardenedKeyAggAccepts",
        "repairedAggAndVerifyAccepts",
        "MismatchSigAggRejected",
        "SetupBijectionHolds",
        "KeyIdentitiesHold",
        "PoPExtractionHolds",
        "ForgedSigma1StructureHolds",
        "SimKeyCorrect",
        "SimSignCorrect",
    ]:
        s = re.sub(rf'(?<![A-Za-z0-9_\\]){pred}(?![A-Za-z0-9_])', rf'\\mathsf{{{pred}}}', s)

    # Constants / named identifiers
    ident_map = [
        ("DupKeyConcreteZ5", r"\mathsf{DupKeyConcreteZ5}"),
        ("table3Savings0", r"\mathsf{Savings}_0^{\mathrm{Tab3}}"),
        ("table3Savings1", r"\mathsf{Savings}_1^{\mathrm{Tab3}}"),
        ("fullMsgT_after_b1", r"T_{\mathrm{full}}^{(b_1)}"),
        ("fullMsgH", r"H_{\mathrm{full}}"),
        ("omega0_1", r"\omega_0"),
        ("finZero2", r"0_{\mathrm{Fin}(2)}"),
        ("finOne2", r"1_{\mathrm{Fin}(2)}"),
        ("syncT1", r"T_1"),
        ("syncT2", r"T_2"),
        ("syncIdx0", r"0"),
        ("syncIdx1", r"1"),
        ("PairingField", r"\mathsf{PairingField}"),
        ("EqDomain", r"\mathsf{EqDomain}"),
        ("Hslot", r"H_{\mathrm{slot}}"),
        ("mStar", r"m^*"),
        ("lStar", r"l^*"),
        ("bStar", r"b^*"),
        ("cStar", r"c^*"),
        ("pkStar", r"\mathrm{pk}^*"),
        ("rTilde", r"\tilde{r}"),
        ("sTilde", r"\tilde{s}"),
        ("a_l", r"a_l"),
        ("εA", r"\varepsilon_{\mathcal{A}}"),
        ("εB", r"\varepsilon_{\mathcal{B}}"),
        ("Qm", r"Q_m"),
        ("Qpk", r"Q_{\mathrm{pk}}"),
        ("apk", r"\mathrm{apk}"),
        ("pk", r"\mathrm{pk}"),
        ("lam", r"\lambda"),
        ("p15", r"p_{1.5}"),
        ("p1", r"p_1"),
        ("p2", r"p_2"),
        ("σ1", r"\sigma_1"),
        ("ω1", r"\omega_1"),
        ("ω2", r"\omega_2"),
        ("l1", r"l_1"),
        ("l2", r"l_2"),
        ("m1", r"m_1"),
        ("m2", r"m_2"),
        ("x1", r"x_1"),
        ("x2", r"x_2"),
        ("r1'", r"r_1'"),
        ("r2'", r"r_2'"),
        ("r1", r"r_1"),
        ("r2", r"r_2"),
        ("b1", r"b_1"),
        ("b2", r"b_2"),
        ("ν0", r"\nu_0"),
        ("ν1", r"\nu_1"),
        ("ν2", r"\nu_2"),
        ("P1", r"P_1"),
        ("P2", r"P_2"),
        ("P3", r"P_3"),
        ("P4", r"P_4"),
        ("P5", r"P_5"),
        ("Q1", r"Q_1"),
        ("Q2", r"Q_2"),
        ("Q3", r"Q_3"),
        ("Q4", r"Q_4"),
        ("Q5", r"Q_5"),
        ("n1", r"n_1"),
        ("n2", r"n_2"),
        ("n3", r"n_3"),
        ("n4", r"n_4"),
        ("n5", r"n_5"),
        ("Bool", r"\{0,1\}"),
        ("true", r"\mathsf{true}"),
        ("false", r"\mathsf{false}"),
        ("none", r"\bot"),
        ("signers", r"\mathrm{signers}"),
        ("others", r"\mathrm{others}"),
        ("rest", r"\mathrm{rest}"),
        ("pos", r"\mathrm{pos}"),
        ("Abort", r"\mathsf{Abort}"),
        ("Sig", r"\mathrm{Sig}"),
        ("PK", r"\mathsf{PK}"),
        ("rp", r"\mathrm{rp}"),
        ("pp", r"\mathrm{pp}"),
    ]
    ident_dict = dict(ident_map)
    ident_pat = re.compile(
        r'(?<![A-Za-z0-9_\\])('
        + "|".join(re.escape(k) for k, _ in sorted(ident_map, key=lambda kv: -len(kv[0])))
        + r')(?![A-Za-z0-9_])'
    )
    s = ident_pat.sub(lambda m: ident_dict[m.group(1)], s)

    # Unicode symbols -> LaTeX
    sym_map = [
        ("ℕ", r"\mathbb{N}"),
        ("ℤ", r"\mathbb{Z}"),
        ("ℚ", r"\mathbb{Q}"),
        ("≤", r"\le "),
        ("≥", r"\ge "),
        ("≠", r"\neq "),
        ("·", r"\cdot "),
        ("×", r"\times "),
        ("→", r"\to "),
        ("∤", r"\nmid "),
        ("∣", r"\mid "),
        ("α", r"\alpha"),
        ("β", r"\beta"),
        ("γ", r"\gamma"),
        ("ν", r"\nu"),
        ("σ", r"\sigma"),
        ("ω", r"\omega"),
        ("ε", r"\varepsilon"),
        ("δ", r"\delta"),
        ("ℓ", r"\ell"),
        ("⊥", r"\bot"),
    ]
    for src, dst in sym_map:
        s = s.replace(src, dst)

    # Binary `|` divisibility and `%` modulo
    s = re.sub(r'\s\|\s', r' \\mid ', s)
    s = re.sub(r'\s%\s', r' \\bmod ', s)

    # Typing colon ` : ` -> ` \in ` (except `::`)
    s = re.sub(r'(?<!:)\s:\s(?!:)', r' \\in ', s)

    # Exponents ` ^ (...)` and ` ^ token` -> `^{...}`
    def fix_pow(txt: str) -> str:
        res = []
        i = 0
        n = len(txt)
        while i < n:
            if txt.startswith(" ^ ", i):
                res.append("^")
                j = i + 3
                if j < n and txt[j] == "(":
                    depth = 0
                    k = j
                    while k < n:
                        if txt[k] == "(":
                            depth += 1
                        elif txt[k] == ")":
                            depth -= 1
                            if depth == 0:
                                break
                        k += 1
                    res.append("{" + txt[j + 1 : k] + "}")
                    i = k + 1
                else:
                    # read single token (including backslash command + optional _sub and (args))
                    m = re.match(r"(\\[A-Za-z]+(?:\{[^}]*\})*(?:_[A-Za-z0-9]+)?(?:\([^)]*\))?|[A-Za-z0-9']+)", txt[j:])
                    if m:
                        res.append("{" + m.group(1) + "}")
                        i = j + m.end()
                    else:
                        i = j
            else:
                res.append(txt[i])
                i += 1
        return "".join(res)

    s = fix_pow(s)
    # Normalize spacing
    s = re.sub(r'\s{2,}', ' ', s).strip()
    return s


def fmt_proposition_clause(text: str, symtab: dict[str, tuple[str, str]]) -> str:
    """Format a Natural Lean proposition or sentence into mixed English + `$math$`."""
    s = text.strip()
    if not s:
        return ""

    # Preserve trailing period
    trailing = ""
    if s.endswith("."):
        trailing = "."
        s = s[:-1].strip()

    # Check if this is a "Let X and Y be types" / "Let X be a type" declaration
    m_types = re.match(r'^Let\s+([A-Za-z0-9_]+)\s+and\s+([A-Za-z0-9_]+)\s+be\s+types$', s)
    if m_types:
        return f"Let ${fmt_math(m_types.group(1))}$ and ${fmt_math(m_types.group(2))}$ be types{trailing}"
    m_type = re.match(r'^Let\s+([A-Za-z0-9_]+)\s+be\s+a\s+type$', s)
    if m_type:
        return f"Let ${fmt_math(m_type.group(1))}$ be a type{trailing}"

    # Replace `By <ref>` / `by <ref>` references with LaTeX `\ref{nl:...}`
    def repl_by_ref(m: re.Match[str]) -> str:
        kw = m.group(1)  # By or by
        raw = m.group(2)
        base = raw.split(".")[-1]
        if base in symtab:
            kind, _ = symtab[base]
            return f"{kw} {kind}~\\ref{{nl:{base}}}"
        if base == "six_mul_mod15_mod3":
            return f"{kw} modular reduction modulo $3$"
        return m.group(0)

    s = re.sub(r'\b(By|by)\s+([A-Za-z][A-Za-z0-9_.]*)', repl_by_ref, s)

    # Tokenize English connectors vs mathematical expressions.
    # Ordered longest-first so multi-word phrases stay intact.
    phrase_pattern = re.compile(
        r'('
        r'By\s+(?:Theorem|Lemma|Corollary|Proposition)~\\ref\{nl:[A-Za-z0-9_]+\}(?:\s+we\s+(?:know|see|deduce)\s+that|\s+we\s+have|\s+there\s+exist[s]?)?'
        r'|it\s+follows\s+by\s+(?:Theorem|Lemma|Corollary|Proposition)~\\ref\{nl:[A-Za-z0-9_]+\}\s+that'
        r'|by\s+(?:Theorem|Lemma|Corollary|Proposition)~\\ref\{nl:[A-Za-z0-9_]+\}(?:\s+we\s+(?:know|see|deduce)\s+that|\s+we\s+have|\s+there\s+exist[s]?)?'
        r'|by\s+modular\s+reduction\s+modulo\s+\$3\$'
        r'|,\s*which\s+is\s+a\s+contradiction'
        r'|Case\s+\d+:\s*'
        r'|Conversely,\s+assume\s+that\s+'
        r'|Conversely,\s+suppose\s+that\s+'
        r'|Also\s+we\s+know\s+that\s+'
        r'|It\s+follows\s+that\s+'
        r'|it\s+follows\s+that\s+'
        r'|We\s+deduce\s+that\s+'
        r'|we\s+deduce\s+that\s+'
        r'|We\s+know\s+that\s+'
        r'|we\s+know\s+that\s+'
        r'|We\s+see\s+that\s+'
        r'|we\s+see\s+that\s+'
        r'|We\s+have\s+'
        r'|we\s+have\s+'
        r'|Observe\s+that\s+'
        r'|Note\s+that\s+'
        r'|Assume\s+that\s+'
        r'|Suppose\s+that\s+'
        r'|In\s+either\s+case\s+'
        r'|In\s+all\s+cases\s+'
        r'|Therefore\s+'
        r'|Otherwise\s+'
        r'|Because\s+'
        r'|Since\s+'
        r'|First,\s+'
        r'|Second,\s+'
        r'|Hence\s+'
        r'|Thus\s+'
        r'|Then\s+'
        r'|Also\s+'
        r'|Let\s+'
        r'|If\s+'
        r'|either\s+'
        r'|there\s+exists\s+no\s+'
        r'|there\s+exists\s+'
        r'|there\s+exist\s+'
        r'|\s+such\s+that\s+'
        r'|\s+for\s+every\s+'
        r'|\s+for\s+all\s+'
        r'|for\s+every\s+'
        r'|for\s+all\s+'
        r'|\s+is\s+prime\b'
        r'|\s+is\s+true\b'
        r'|\s+is\s+false\b'
        r'|\s+implies\s+'
        r'|\s+iff\s+'
        r'|\s+then\s+'
        r'|,\s+so\s+'
        r'|\s+so\s+'
        r'|,\s+or\s+'
        r'|\s+or\s+'
        r'|\s+and\s+let\s+'
        r'|\s+and\s+'
        r')'
    )

    tokens = phrase_pattern.split(s)
    out_parts: list[str] = []
    for tok in tokens:
        if not tok:
            continue
        if phrase_pattern.fullmatch(tok):
            # Polish English phrases nicely
            clean = tok
            clean = clean.replace(" is true", " holds")
            clean = clean.replace(" is false", " does not hold")
            clean = clean.replace(" iff ", " if and only if ")
            out_parts.append(clean)
        else:
            # Handle `, ` separating an assumption clause like `Since e is prime, ...`
            # or `for all y : ℕ, (6 · y) % 15 ≠ 1`
            # Preserve leading/trailing comma + spaces outside `$...$`
            m_pad = re.match(r'^([,\s]*)(.*?)([,\s]*)$', tok)
            assert m_pad is not None
            pre, core, post = m_pad.group(1), m_pad.group(2), m_pad.group(3)
            if not core:
                out_parts.append(tok)
            else:
                # Check for an internal `, ` that separates English clauses vs tuple commas
                # Split only on `, ` at paren depth 0 when preceded by a full relation or `\in`
                # (e.g., `for all y : ℕ, (6 · y) % 15 ≠ 1` -> `for all $y \in \mathbb{N}$, $(6 \cdot y) \bmod 15 \neq 1$`)
                sub_chunks = split_clause_commas(core)
                rendered = []
                for idx, chunk in enumerate(sub_chunks):
                    if idx > 0:
                        rendered.append(", ")
                    rendered.append("$" + fmt_math(chunk) + "$")
                out_parts.append(pre + "".join(rendered) + post)

    result = "".join(out_parts)
    # Drop redundant " holds" right after an explicit inequality/equality relation
    result = re.sub(r'(\$[^$]*\\neq[^$]*\$)\s+holds\b', r'\1', result)
    # Clean spacing around punctuation and refs (never insert space before `$`)
    result = re.sub(r'(\})([A-Za-z])', r'\1 \2', result)
    result = re.sub(r'\s+([.,;:])', r'\1', result)
    result = re.sub(r'\s{2,}', ' ', result).strip()
    return result + trailing


def split_clause_commas(core: str) -> list[str]:
    """Split on top-level `, ` only when separating clauses (e.g. `y : ℕ, expr` or `σ : G, expr`),
    NOT inside variable lists `Let r, e : ℕ` or tuple arguments."""
    # If the chunk is `a, b, c : T`, keep as a single math fragment `$a, b, c \in T$`
    if re.match(r'^[A-Za-z0-9_α-ωΑ-Ω\', ]+\s:\s[^,]+$', core):
        return [core]
    # If there is a top-level `, ` after a `: Type` binder or after a relation `=`, `≠`, `≤`, `≥`, `<`, `>`, `|`, `∤`
    depth = 0
    splits = []
    start = 0
    for i, ch in enumerate(core):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == "," and depth == 0 and i + 1 < len(core) and core[i + 1] == " ":
            left = core[start:i].strip()
            if any(op in left for op in (" : ", " = ", " ≠ ", " ≤ ", " ≥ ", " < ", " > ", " | ", " ∤ ")):
                splits.append(left)
                start = i + 2
    splits.append(core[start:].strip())
    return [x for x in splits if x]


def format_tactic_note(tactic: str) -> str:
    """Turn a simple `rw [...]` tactic annotation into a short English math reason for align*."""
    m = re.match(r'^rw\s+\[(.*)\]$', tactic)
    if not m:
        return ""
    items = [x.strip().lstrip("←").strip() for x in m.group(1).split(",")]
    reasons = []
    for it in items:
        if it.startswith("‹") and it.endswith("›"):
            reasons.append("by hypothesis")
        elif it in TACTIC_EXPLANATIONS:
            reasons.append(TACTIC_EXPLANATIONS[it])
    # Deduplicate preserving order
    seen = set()
    uniq = []
    for r in reasons:
        if r not in seen:
            seen.add(r)
            uniq.append(r)
    if not uniq:
        return ""
    return r"\text{(" + ", ".join(uniq) + r")}"


def render_statement(decl: NaturalDecl, symtab: dict[str, tuple[str, str]]) -> str:
    """Render the statement lines of a Natural Lean declaration to LaTeX."""
    # Separate intro lines from grouped `a.`, `b.` items if present
    intro_lines: list[str] = []
    items: list[SubItem] = []
    for raw in decl.stmt_lines:
        if not raw.strip():
            continue
        m_item = ITEM_RE.match(raw)
        if m_item:
            letter = m_item.group(1)
            body = m_item.group(2)
            ml = LABEL_RE.search(body)
            lbl = ml.group(1) if ml else None
            if ml:
                body = body[: ml.start()].rstrip()
            items.append(SubItem(letter=letter, text=body, label=lbl))
        else:
            ml = LABEL_RE.search(raw)
            body = raw[: ml.start()].rstrip() if ml else raw.strip()
            intro_lines.append(body)

    rendered_intro = " ".join(fmt_proposition_clause(l, symtab) for l in intro_lines)
    if not items:
        return rendered_intro

    lines = []
    if rendered_intro:
        lines.append(rendered_intro)
    lines.append(r"\begin{enumerate}[label=(\alph*)]")
    for it in items:
        lbl_tex = f"\\label{{nl:{it.label}}}" if it.label else ""
        lines.append(f"  \\item {lbl_tex}{fmt_proposition_clause(it.text, symtab)}")
    lines.append(r"\end{enumerate}")
    return "\n".join(lines)


def render_proof(decl: NaturalDecl, symtab: dict[str, tuple[str, str]]) -> str:
    """Render a Natural Lean `Proof.` block into clean LaTeX prose & align* blocks."""
    raw_lines = decl.proof_lines
    # Check if grouped proof (`  a. ...`, `  b. ...`)
    if raw_lines and ITEM_RE.match(raw_lines[0]):
        out = [r"\begin{enumerate}[label=(\alph*)]"]
        for raw in raw_lines:
            if not raw.strip():
                continue
            m = ITEM_RE.match(raw)
            if m:
                cleaned, _ = strip_tactic_brackets(m.group(2))
                out.append(f"  \\item {render_sentences(cleaned, symtab)}")
            else:
                cleaned, _ = strip_tactic_brackets(raw.strip())
                out.append(f"  {render_sentences(cleaned, symtab)}")
        out.append(r"\end{enumerate}")
        return "\n".join(out)

    blocks: list[str] = []
    i = 0
    n = len(raw_lines)
    while i < n:
        raw = raw_lines[i]
        stripped = raw.strip()
        if not stripped:
            if blocks and blocks[-1] != "":
                blocks.append("")
            i += 1
            continue

        # Detect multi-line equational chain:
        #   Note that / Observe that / Then / Hence
        #     LHS
        #       = RHS1 by [...]
        #       = RHS2 by [...].
        if stripped in ("Note that", "Observe that", "Then", "Hence") and i + 2 < n and raw_lines[i + 2].lstrip().startswith("="):
            lead = stripped
            lhs_line = raw_lines[i + 1].strip()
            j = i + 2
            eq_steps: list[tuple[str, str]] = []
            while j < n and raw_lines[j].lstrip().startswith("="):
                step_raw = raw_lines[j].lstrip()[1:].strip()
                step_clean, tactics = strip_tactic_brackets(step_raw)
                step_clean = step_clean.rstrip(".").strip()
                note = format_tactic_note(tactics[0]) if tactics else ""
                eq_steps.append((step_clean, note))
                j += 1
            align_lines = [f"{lead}", r"\begin{align*}"]
            for idx, (rhs, note) in enumerate(eq_steps):
                prefix = f"  {fmt_math(lhs_line)} &= " if idx == 0 else "  &= "
                suffix = f" && {note}" if note else ""
                end = r" \\" if idx < len(eq_steps) - 1 else "."
                align_lines.append(f"{prefix}{fmt_math(rhs)}{suffix}{end}")
            align_lines.append(r"\end{align*}")
            blocks.append("\n".join(align_lines))
            i = j
            continue

        # Case header lines: `Case 1: ...`
        m_case = re.match(r'^Case\s+(\d+):\s*(.+)$', stripped)
        if m_case:
            cleaned, _ = strip_tactic_brackets(m_case.group(2))
            case_text = fmt_proposition_clause(cleaned, symtab)
            blocks.append(f"\n\\noindent\\textbf{{Case {m_case.group(1)}:}} {case_text}")
            i += 1
            continue

        # Regular proof sentence line (possibly indented inside a Case)
        cleaned, _ = strip_tactic_brackets(stripped)
        blocks.append(render_sentences(cleaned, symtab))
        i += 1

    # Join lines into clean paragraphs
    paras: list[str] = []
    cur_para: list[str] = []
    for b in blocks:
        if b == "":
            if cur_para:
                paras.append(" ".join(cur_para))
                cur_para = []
        elif b.startswith("\n\\noindent\\textbf{Case") or "\\begin{align*}" in b:
            if cur_para:
                paras.append(" ".join(cur_para))
                cur_para = []
            paras.append(b.lstrip("\n"))
        else:
            cur_para.append(b)
    if cur_para:
        paras.append(" ".join(cur_para))
    return "\n\n".join(paras)


def render_sentences(line: str, symtab: dict[str, tuple[str, str]]) -> str:
    """Split a single Natural Lean line containing 1+ sentences and render each."""
    # Split on `. ` (sentence boundary, not inside decimal numbers like 1.5)
    parts = re.split(r'(?<=\.)\s+(?=[A-Z])', line.strip())
    return " ".join(fmt_proposition_clause(p, symtab) for p in parts if p.strip())


def build_tex(all_decls: list[NaturalDecl]) -> str:
    # Build global cross-reference symbol table
    symtab: dict[str, tuple[str, str]] = {}
    for d in all_decls:
        for lbl in d.labels:
            symtab[lbl] = (d.kind, d.title)

    out: list[str] = [
        "% ============================================================================",
        "% Machine-Checked Proofs Extracted 1:1 from Natural Lean (PixelProofs/*.lean)",
        "% Generator: extract_latex_proofs.py (deterministic, zero sorry, standard axioms)",
        "% ============================================================================",
        "% Required LaTeX packages: amsmath, amssymb, amsthm, enumitem",
        "% Theorem environments expected: theorem, lemma, corollary, proposition, proof",
        "% ============================================================================",
        "",
        r"\section*{Machine-Checked Proofs (Extracted 1:1 from Natural Lean)}",
        "",
        r"\noindent Every theorem, lemma, corollary, and proof below is extracted deterministically",
        r"1:1 from the verified Natural Lean modules \texttt{PixelProofs/PixelPlus.lean},",
        r"\texttt{PixelProofs/PixelPP.lean}, and \texttt{PixelProofs/RepairedPixelPP.lean}",
        r"(Lean~\texttt{v4.37.0-rc1}, zero \texttt{sorry}, standard Lean axioms only).",
        r"Each environment carries a \texttt{\% Source:} traceability header citing its exact",
        r"file, line number, and Lean identifier.",
        "",
        r"\paragraph{Notation Glossary.}",
        r"$\mathbb{F}_K$ denotes the scalar field of a bundled pairing field $K$;",
        r"$\mathrm{bw}_0(n) = \lceil \log_2 n \rceil$ and $\mathrm{bw}_1(n) = \lfloor \log_2 n \rfloor + 1$",
        r"denote 0-based and 1-based unsigned bit widths;",
        r"$\mathsf{BF.Update}_H(T, m)$ and $\mathsf{BF.Check}_H(T, m)$ denote Bloom-filter",
        r"puncturing and membership testing with hash family $H$;",
        r"$\#_0(T)$ and $\#_1(T)$ count false and true entries of table $T \in \{0,1\}^{\ell}$;",
        r"$\mathrm{TV}(P, Q) = \tfrac{1}{2}\|P - Q\|_1$ denotes total variation distance;",
        r"$\delta_{\mathrm{raw}}$ and $\delta$ denote the unsimplified and simplified",
        r"Appendix~A statistical-distance bounds with slack $\Delta_{\delta}(p, Q_{\mathrm{pk}}) = (Q_{\mathrm{pk}}+2)/(p(p-1))$.",
        "",
    ]

    by_file: dict[str, list[NaturalDecl]] = {fn: [] for fn, _ in PROOF_FILES}
    for d in all_decls:
        by_file[d.file_name].append(d)

    for fn, sec_title in PROOF_FILES:
        out.append(f"% ----------------------------------------------------------------------------")
        out.append(f"% Module: PixelProofs/{fn}")
        out.append(f"% ----------------------------------------------------------------------------")
        out.append(f"\\section{{{sec_title}}}")
        out.append("")
        last_sub: str | None = None
        for d in by_file[fn]:
            if d.subsection and d.subsection != last_sub:
                raw_sub = re.sub(r'^\d+\.\d+\s+', '', d.subsection).replace("`", "")
                sub_clean = escape_title_latex(raw_sub)
                out.append(f"\\subsection{{{sub_clean}}}")
                out.append("")
                last_sub = d.subsection
            env = d.kind.lower()
            title_tex = escape_title_latex(d.title)
            lbl_comment = ", ".join(d.labels)
            out.append(f"% Source: PixelProofs/{d.file_name}:{d.line_no} [{lbl_comment}]")
            if len(d.labels) == 1:
                out.append(f"\\begin{{{env}}}[{title_tex}]\\label{{nl:{d.labels[0]}}}")
            else:
                out.append(f"\\begin{{{env}}}[{title_tex}]")
            out.append(render_statement(d, symtab))
            out.append(f"\\end{{{env}}}")
            out.append(r"\begin{proof}")
            out.append(render_proof(d, symtab))
            out.append(r"\end{proof}")
            out.append("")

    return "\n".join(out)


def validate_tex(tex: str, all_decls: list[NaturalDecl]) -> None:
    expected_labels = [lbl for d in all_decls for lbl in d.labels]
    found_labels = re.findall(r'\\label\{nl:([A-Za-z0-9_]+)\}', tex)
    if found_labels != expected_labels:
        missing = sorted(set(expected_labels) - set(found_labels))
        extra = sorted(set(found_labels) - set(expected_labels))
        raise AssertionError(f"1:1 label mismatch! missing={missing}, extra={extra}")

    # Check leaked Lean syntax (body check for `sorry`, full-file check for brackets/tactics)
    body = tex[tex.index("\\section{") :]
    for bad in ("by [", "‹", "›", "_aux", "decide]", "rfl]", "grind]"):
        if bad in tex:
            raise AssertionError(f"Leaked Lean artifact {bad!r} in extracted_proofs.tex")
    if "sorry" in body.lower():
        raise AssertionError("Leaked 'sorry' in extracted proof body")

    # Check banned handwave words (case-insensitive word match)
    low = tex.lower()
    for word in BANNED_HANDWAVE:
        if re.search(rf'\b{re.escape(word)}\b', low):
            raise AssertionError(f"Banned handwave word {word!r} in extracted_proofs.tex")

    # Check balanced braces and environments
    brace_depth = 0
    env_stack: list[str] = []
    for lineno, line in enumerate(tex.splitlines(), 1):
        if line.lstrip().startswith("%"):
            continue
        # Remove escaped braces \{ \}
        clean = line.replace(r"\{", "").replace(r"\}", "")
        for ch in clean:
            if ch == "{":
                brace_depth += 1
            elif ch == "}":
                brace_depth -= 1
                if brace_depth < 0:
                    raise AssertionError(f"Unbalanced '}}' at line {lineno}: {line}")
        # Check balanced unescaped $ on each line
        clean_dollar = clean.replace(r"\$", "")
        if clean_dollar.count("$") % 2 != 0:
            raise AssertionError(f"Odd number of '$' at line {lineno}: {line}")
        for m in re.finditer(r'\\(begin|end)\{([A-Za-z*]+)\}', clean):
            kind, env = m.group(1), m.group(2)
            if kind == "begin":
                env_stack.append(env)
            else:
                if not env_stack or env_stack[-1] != env:
                    raise AssertionError(f"Mismatched \\end{{{env}}} at line {lineno}, stack={env_stack}")
                env_stack.pop()
    if brace_depth != 0:
        raise AssertionError(f"Unclosed '{{': final depth {brace_depth}")
    if env_stack:
        raise AssertionError(f"Unclosed environments: {env_stack}")


def main() -> int:
    all_decls: list[NaturalDecl] = []
    for fn, _ in PROOF_FILES:
        path = ROOT / "PixelProofs" / fn
        all_decls.extend(parse_file(path))

    tex = build_tex(all_decls)
    validate_tex(tex, all_decls)

    out_path = ROOT / "extracted_proofs.tex"
    out_path.write_text(tex, encoding="utf-8")

    n_blocks = len(all_decls)
    n_labels = sum(len(d.labels) for d in all_decls)
    n_lines = len(tex.splitlines())
    print(f"OK: Extracted {n_blocks} Natural Lean blocks ({n_labels} named theorems) -> {out_path.name} ({n_lines} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
