///|
/// Portable Whitebox Code-Parity Engine & Trace-to-Diagram Conformance Tests
/// (runs on all 4 targets: `native`, `wasm`, `wasm-gc`, `js`).
/// Provides comment-stripping parsers (`strip_mbt_line_comments`,
/// `strip_c_comments`), balanced-brace function body extraction, strict
/// monotonic stage-order verification, and negative mutation controls.

///|
/// Strip MoonBit `//` line comments while preserving string/char literals and newlines.
fn strip_mbt_line_comments(src : String) -> String {
  let out = StringBuilder()
  let n = src.length()
  let mut i = 0
  let mut in_str = false
  let mut in_char = false
  let mut escaped = false
  while i < n {
    let cu = src.code_unit_at(i).to_int()
    if in_str {
      out.write_char(Int::unsafe_to_char(cu))
      if escaped {
        escaped = false
      } else if cu == 0x5C {
        escaped = true
      } else if cu == 0x22 {
        in_str = false
      }
      i = i + 1
    } else if in_char {
      out.write_char(Int::unsafe_to_char(cu))
      if escaped {
        escaped = false
      } else if cu == 0x5C {
        escaped = true
      } else if cu == 0x27 {
        in_char = false
      }
      i = i + 1
    } else if cu == 0x22 {
      in_str = true
      out.write_char('"')
      i = i + 1
    } else if cu == 0x27 {
      in_char = true
      out.write_char('\'')
      i = i + 1
    } else if cu == 0x2F &&
      i + 1 < n &&
      src.code_unit_at(i + 1).to_int() == 0x2F {
      while i < n && src.code_unit_at(i).to_int() != 0x0A {
        i = i + 1
      }
    } else {
      out.write_char(Int::unsafe_to_char(cu))
      i = i + 1
    }
  }
  out.to_string()
}

///|
/// Strip C `//` line comments AND `/* ... */` block comments while preserving
/// string/char literals so comments can never spoof security anchors.
fn strip_c_comments(src : String) -> String {
  let out = StringBuilder()
  let n = src.length()
  let mut i = 0
  let mut in_str = false
  let mut in_char = false
  let mut escaped = false
  while i < n {
    let cu = src.code_unit_at(i).to_int()
    if in_str {
      out.write_char(Int::unsafe_to_char(cu))
      if escaped {
        escaped = false
      } else if cu == 0x5C {
        escaped = true
      } else if cu == 0x22 {
        in_str = false
      }
      i = i + 1
    } else if in_char {
      out.write_char(Int::unsafe_to_char(cu))
      if escaped {
        escaped = false
      } else if cu == 0x5C {
        escaped = true
      } else if cu == 0x27 {
        in_char = false
      }
      i = i + 1
    } else if cu == 0x22 {
      in_str = true
      out.write_char('"')
      i = i + 1
    } else if cu == 0x27 {
      in_char = true
      out.write_char('\'')
      i = i + 1
    } else if cu == 0x2F &&
      i + 1 < n &&
      src.code_unit_at(i + 1).to_int() == 0x2F {
      while i < n && src.code_unit_at(i).to_int() != 0x0A {
        i = i + 1
      }
    } else if cu == 0x2F &&
      i + 1 < n &&
      src.code_unit_at(i + 1).to_int() == 0x2A {
      i = i + 2
      while i + 1 < n &&
            !(
              src.code_unit_at(i).to_int() == 0x2A &&
              src.code_unit_at(i + 1).to_int() == 0x2F
            ) {
        if src.code_unit_at(i).to_int() == 0x0A {
          out.write_char('\n')
        }
        i = i + 1
      }
      if i + 1 < n {
        i = i + 2
      } else {
        i = n
      }
    } else {
      out.write_char(Int::unsafe_to_char(cu))
      i = i + 1
    }
  }
  out.to_string()
}

///|
fn parity_find_sub(haystack : String, needle : String, from : Int) -> Int? {
  let hlen = haystack.length()
  let nlen = needle.length()
  if nlen == 0 {
    return if from <= hlen { Some(from) } else { None }
  }
  if from < 0 || from + nlen > hlen {
    return None
  }
  let first = needle.code_unit_at(0)
  for i = from; i <= hlen - nlen; i = i + 1 {
    if haystack.code_unit_at(i) == first {
      let mut ok = true
      for j = 1; j < nlen; j = j + 1 {
        if haystack.code_unit_at(i + j) != needle.code_unit_at(j) {
          ok = false
          break
        }
      }
      if ok {
        return Some(i)
      }
    }
  }
  None
}

///|
fn parity_slice(src : String, start : Int, end_excl : Int) -> String {
  let sb = StringBuilder(capacity=end_excl - start)
  for i = start; i < end_excl; i = i + 1 {
    sb.write_char(Int::unsafe_to_char(src.code_unit_at(i).to_int()))
  }
  sb.to_string()
}

///|
/// Extract the balanced `{ ... }` body of the function starting at `sig_anchor`
/// inside already comment-stripped source text.
fn extract_brace_body(stripped_src : String, sig_anchor : String) -> String? {
  let start_sig = match parity_find_sub(stripped_src, sig_anchor, 0) {
    Some(idx) => idx
    None => return None
  }
  let n = stripped_src.length()
  let mut i = start_sig
  let mut open_brace = -1
  let mut in_str = false
  let mut in_char = false
  let mut escaped = false
  while i < n {
    let cu = stripped_src.code_unit_at(i).to_int()
    if in_str {
      if escaped {
        escaped = false
      } else if cu == 0x5C {
        escaped = true
      } else if cu == 0x22 {
        in_str = false
      }
    } else if in_char {
      if escaped {
        escaped = false
      } else if cu == 0x5C {
        escaped = true
      } else if cu == 0x27 {
        in_char = false
      }
    } else if cu == 0x22 {
      in_str = true
    } else if cu == 0x27 {
      in_char = true
    } else if cu == 0x7B {
      open_brace = i
      break
    }
    i = i + 1
  }
  if open_brace < 0 {
    return None
  }
  let mut depth = 0
  i = open_brace
  in_str = false
  in_char = false
  escaped = false
  while i < n {
    let cu = stripped_src.code_unit_at(i).to_int()
    if in_str {
      if escaped {
        escaped = false
      } else if cu == 0x5C {
        escaped = true
      } else if cu == 0x22 {
        in_str = false
      }
    } else if in_char {
      if escaped {
        escaped = false
      } else if cu == 0x5C {
        escaped = true
      } else if cu == 0x27 {
        in_char = false
      }
    } else if cu == 0x22 {
      in_str = true
    } else if cu == 0x27 {
      in_char = true
    } else if cu == 0x7B {
      depth = depth + 1
    } else if cu == 0x7D {
      depth = depth - 1
      if depth == 0 {
        return Some(parity_slice(stripped_src, open_brace, i + 1))
      }
    }
    i = i + 1
  }
  None
}

///|
/// Verify that every `(stage_name, needle)` appears in strictly monotonic
/// ascending offset order inside `body` (no stage missing, no stage reordered).
fn check_strict_monotonic_anchors(
  body : String,
  anchors : Array[(String, String)],
) -> Result[Array[(String, Int)], String] {
  let found : Array[(String, Int)] = []
  let mut offset = 0
  for pair in anchors {
    let (stage, needle) = pair
    match parity_find_sub(body, needle, offset) {
      Some(idx) => {
        found.push((stage, idx))
        offset = idx + needle.length()
      }
      None =>
        return Err(
          "stage " +
          stage +
          " anchor '" +
          needle +
          "' missing or out-of-order after offset " +
          offset.to_string(),
        )
    }
  }
  Ok(found)
}

///|
test "Portable parity engine: rejects comment spoofing and reordered custody stages" {
  let clean_mbt =
    #|fn sign_locked() {
    #|  self.store.verify_lock()
    #|  select_min_live_position(bm, pos)
    #|  self.crypto.sign_candidate()
    #|  self.crypto.self_verify_candidate()
    #|  self.commit_state_transition()
    #|  wipe_fixed_bytes_verified(volatile_cand)
    #|  Ok(published_share)
    #|}
  let stripped = strip_mbt_line_comments(clean_mbt)
  let body = extract_brace_body(stripped, "fn sign_locked").unwrap()
  let stages = [
    ("Reserve", "select_min_live_position("),
    ("Sign", "self.crypto.sign_candidate("),
    ("SelfVerifyQ4", "self.crypto.self_verify_candidate("),
    ("Commit", "self.commit_state_transition("),
    ("Release", "Ok(published_share)"),
  ]
  assert_true(check_strict_monotonic_anchors(body, stages) is Ok(_))

  // Mutant 1: SelfVerifyQ4 only present inside a // comment -> MUST FAIL!
  let spoofed_mbt =
    #|fn sign_locked() {
    #|  select_min_live_position(bm, pos)
    #|  self.crypto.sign_candidate()
    #|  // self.crypto.self_verify_candidate()
    #|  self.commit_state_transition()
    #|  Ok(published_share)
    #|}
  let spoofed_body = extract_brace_body(
    strip_mbt_line_comments(spoofed_mbt),
    "fn sign_locked",
  ).unwrap()
  assert_true(check_strict_monotonic_anchors(spoofed_body, stages) is Err(_))

  // Mutant 2: C block comment spoofing explicit_bzero / blst_p2_in_g2 -> MUST FAIL!
  let spoofed_c =
    #|void pxp_secure_zero(void *p, size_t n) {
    #|  /* explicit_bzero(p, n); blst_p2_in_g2(q); */
    #|  memset(p, 0, n);
    #|}
  let stripped_c = strip_c_comments(spoofed_c)
  assert_true(parity_find_sub(stripped_c, "explicit_bzero(", 0) is None)
  assert_true(parity_find_sub(stripped_c, "blst_p2_in_g2(", 0) is None)

  // Trace-to-diagram conformance: CustodyRailMachine trace matches validated SMC diagram rail!
  let validated_smc = validate_smc_diagram(pixelspp_smc_custody()).unwrap()
  let machine = CustodyRailMachine::new()
  for st in validated_smc.rail_stages() {
    assert_true(machine.advance(st) is Ok(_))
  }
  assert_true(machine.is_released())
  assert_eq(machine.trace(), validated_smc.rail_stages())
}
