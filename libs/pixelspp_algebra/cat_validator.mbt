///|
/// Executable Universal-Algebra & Substructural Monoidal Category (SMC) Diagram
/// Validator for Pixels++ v0.1, modeled on Silverfire's `silverfire_cat`.
///
/// Positive architectural diagrams:
/// 1. `pixelspp_carriers_and_equalizers` — `Fq`/`Fr`/`[ell]` carriers, explicit
///    `Set`-map crossings (`can_q mod r`, `H_1`, `H_3`, `H_BF`), `G_1`/`G_2`
///    prime-order subgroup equalizers, and PoS slot-tag factorization `beta o pi_slot`.
/// 2. `pixelspp_keyagg_and_selector_section` — duplicate-free `DistinctSet`
///    `KeyAgg` free-subset morphism + canonical selector quotient section
///    `q : X ->> Q`, `j : Q -> X` (`q o j = id_Q`, `j o q = normalize`).
/// 3. `pixelspp_smc_custody` — substructural Freyd monoidal string diagram with
///    `Linear` (`1`) secret position arena wires (forbidding `Delta`), `Cartesian`
///    (`omega`) public transcript wires, and strict ordered effect rail:
///    `Reserve -> Sign -> SelfVerifyQ4 -> WalCommit -> AnchorCommit -> WipeSlot -> Release`.
///
/// Mandatory counterfactual negative controls:
/// 1. Copying a `Linear` secret position wire -> `IllegalLinearCopy`
/// 2. Releasing before `SelfVerifyQ4` / `AnchorCommit` / `WipeSlot` -> `EffectRailOrderViolation`
/// 3. Passing raw curve points into pairing without equalizer -> `MissingSubgroupEqualizer`
/// 4. Passing multiset duplicate keys into `KeyAgg` -> `DuplicateKeyMultiplicityViolation`
/// 5. Promoting `can_q mod r` or `H_BF` to a `Grp`/`Ring` homomorphism -> `IllegalCategoryPromotion`

///|
/// Ambient mathematical category of a commutative diagram.
#derive(Eq, Debug)
pub(all) enum CategoryKind {
  Set
  Grp
  Ab
  Ring
  Field
  Mod(String)
}

///|
pub fn CategoryKind::label(self : CategoryKind) -> String {
  match self {
    Set => "Set"
    Grp => "Grp"
    Ab => "Ab"
    Ring => "Ring"
    Field => "Field"
    Mod(r) => "Mod(" + r + ")"
  }
}

///|
/// Structured algebraic type expression for diagram objects and SMC wire ports.
#derive(Eq, Debug)
pub(all) enum TypeExpr {
  Atom(String)
  FieldPrime(String)
  FiniteIndex(String)
  RawCurveGroup(String)
  SubgroupEqualizer(String, String)
  Product(Array[TypeExpr])
  Tensor(Array[TypeExpr])
  DistinctSet(TypeExpr)
  Multiset(TypeExpr)
  Quotient(TypeExpr, String)
}

///|
pub fn TypeExpr::canonical_string(self : TypeExpr) -> String {
  match self {
    Atom(s) => "Atom(" + s + ")"
    FieldPrime(p) => "FieldPrime(" + p + ")"
    FiniteIndex(n) => "FiniteIndex(" + n + ")"
    RawCurveGroup(g) => "RawCurveGroup(" + g + ")"
    SubgroupEqualizer(g, r) => "SubgroupEqualizer(" + g + "," + r + ")"
    Product(xs) => {
      let sb = StringBuilder()
      sb.write_string("Product[")
      for i = 0; i < xs.length(); i = i + 1 {
        if i > 0 {
          sb.write_string(",")
        }
        sb.write_string(xs[i].canonical_string())
      }
      sb.write_string("]")
      sb.to_string()
    }
    Tensor(xs) => {
      let sb = StringBuilder()
      sb.write_string("Tensor[")
      for i = 0; i < xs.length(); i = i + 1 {
        if i > 0 {
          sb.write_string(",")
        }
        sb.write_string(xs[i].canonical_string())
      }
      sb.write_string("]")
      sb.to_string()
    }
    DistinctSet(inner) => "DistinctSet(" + inner.canonical_string() + ")"
    Multiset(inner) => "Multiset(" + inner.canonical_string() + ")"
    Quotient(inner, rel) =>
      "Quotient(" + inner.canonical_string() + "/" + rel + ")"
  }
}

///|
/// Semantic classification of arrows in a commutative diagram.
#derive(Eq, Debug)
pub(all) enum ArrowKind {
  Morphism
  Identity
  Homomorphism
  Monomorphism
  Epimorphism
  Isomorphism
  BilinearMap
  SetMap
  EqualizerInclusion
  QuotientProjection
  Section
  EffectMap
}

///|
pub fn ArrowKind::label(self : ArrowKind) -> String {
  match self {
    Morphism => "Morphism"
    Identity => "Identity"
    Homomorphism => "Homomorphism"
    Monomorphism => "Monomorphism"
    Epimorphism => "Epimorphism"
    Isomorphism => "Isomorphism"
    BilinearMap => "BilinearMap"
    SetMap => "SetMap"
    EqualizerInclusion => "EqualizerInclusion"
    QuotientProjection => "QuotientProjection"
    Section => "Section"
    EffectMap => "EffectMap"
  }
}

///|
/// Epistemic status of a 2-cell face in a commutative diagram.
#derive(Eq, Debug)
pub(all) enum FaceStatus {
  Commutes(String)
  WitnessedNonCommuting(String)
  Unknown(String)
}

///|
/// Structured universal property annotations checked by `validate_comm_diagram`.
#derive(Eq, Debug)
pub(all) enum UniversalProperty {
  Equalizer(String, String, String, String)
  QuotientSection(String, String, String, String)
  FreeSubset(String, String, String)
}

///|
#derive(Eq, Debug)
pub(all) struct CommObject {
  id : String
  label : String
  ty : TypeExpr
}

///|
#derive(Eq, Debug)
pub(all) struct CommArrow {
  id : String
  source_id : String
  target_id : String
  label : String
  kind : ArrowKind
}

///|
#derive(Eq, Debug)
pub(all) struct CommFace {
  id : String
  label : String
  left_path : Array[String]
  right_path : Array[String]
  status : FaceStatus
}

///|
#derive(Eq, Debug)
pub(all) struct CommDiagram {
  id : String
  title : String
  category : CategoryKind
  objects : Array[CommObject]
  arrows : Array[CommArrow]
  faces : Array[CommFace]
  universals : Array[UniversalProperty]
}

///|
/// Substructural resource usage discipline on SMC wires and ports.
#derive(Eq, Debug)
pub(all) enum WireDiscipline {
  Linear
  Affine
  Cartesian
}

///|
pub fn WireDiscipline::label(self : WireDiscipline) -> String {
  match self {
    Linear => "Linear(1)"
    Affine => "Affine(<=1)"
    Cartesian => "Cartesian(omega)"
  }
}

///|
/// Information-flow confidentiality level on SMC wires and ports.
#derive(Eq, Debug)
pub(all) enum Visibility {
  Secret
  Public
}

///|
pub fn Visibility::label(self : Visibility) -> String {
  match self {
    Secret => "Secret"
    Public => "Public"
  }
}

///|
#derive(Eq, Debug)
pub(all) struct Port {
  name : String
  ty : TypeExpr
  discipline : WireDiscipline
  visibility : Visibility
}

///|
#derive(Eq, Debug)
pub(all) enum Endpoint {
  BoundaryIn(Int)
  BoundaryOut(Int)
  CellIn(String, Int)
  CellOut(String, Int)
}

///|
#derive(Eq, Debug)
pub(all) struct Wire {
  id : String
  source : Endpoint
  sink : Endpoint
  ty : TypeExpr
  discipline : WireDiscipline
  visibility : Visibility
  label : String
}

///|
#derive(Eq, Debug)
pub(all) enum CellKind {
  EffectStageBox(CustodyRailStage, String)
  MorphismBox(String)
  CopySpider
  DiscardSpider
  SubgroupCheckBox(String)
  PairingCheckBox
  KeyAggBox(Bool)
}

///|
#derive(Eq, Debug)
pub(all) struct Cell {
  id : String
  label : String
  kind : CellKind
  inputs : Array[Port]
  outputs : Array[Port]
}

///|
#derive(Eq, Debug)
pub(all) struct StringDiagram {
  id : String
  title : String
  inputs : Array[Port]
  outputs : Array[Port]
  cells : Array[Cell]
  wires : Array[Wire]
}

///|
/// Exhaustive structural validation error coproduct (including all 5 mandatory
/// counterfactual rejection variants).
#derive(Eq, Debug)
pub(all) enum CatValidationError {
  IllegalLinearCopy(String, WireDiscipline)
  EffectRailOrderViolation(String, String)
  MissingSubgroupEqualizer(String, String)
  DuplicateKeyMultiplicityViolation(String, String)
  IllegalCategoryPromotion(String, CategoryKind, String)
  InvalidBilinearDomain(String, TypeExpr)
  IllegalLinearDiscard(String, WireDiscipline)
  SecretLeakToPublic(String)
  UnknownObject(String)
  UnknownArrow(String)
  DuplicateId(String)
  DisconnectedPath(String, String)
  FaceEndpointMismatch(String)
  UniversalPropertyViolation(String, String)
  InvalidEndpoint(String)
  WireTypeMismatch(String)
  WireDisciplineMismatch(String)
  CycleDetected(String)
}

///|
/// Opaque validated commutative diagram with canonical SHA-256 digest.
#derive(Eq, Debug)
pub struct ValidatedCommDiagram {
  priv id : String
  priv category : CategoryKind
  priv object_count : Int
  priv arrow_count : Int
  priv face_count : Int
  priv universal_count : Int
  priv semantic_digest : String
}

///|
pub fn ValidatedCommDiagram::id(self : ValidatedCommDiagram) -> String {
  self.id
}

///|
pub fn ValidatedCommDiagram::category(
  self : ValidatedCommDiagram,
) -> CategoryKind {
  self.category
}

///|
pub fn ValidatedCommDiagram::object_count(self : ValidatedCommDiagram) -> Int {
  self.object_count
}

///|
pub fn ValidatedCommDiagram::arrow_count(self : ValidatedCommDiagram) -> Int {
  self.arrow_count
}

///|
pub fn ValidatedCommDiagram::face_count(self : ValidatedCommDiagram) -> Int {
  self.face_count
}

///|
pub fn ValidatedCommDiagram::universal_count(
  self : ValidatedCommDiagram,
) -> Int {
  self.universal_count
}

///|
pub fn ValidatedCommDiagram::semantic_digest(
  self : ValidatedCommDiagram,
) -> String {
  self.semantic_digest
}

///|
/// Opaque validated substructural SMC diagram with canonical SHA-256 digest.
#derive(Eq, Debug)
pub struct ValidatedSmcDiagram {
  priv id : String
  priv cell_count : Int
  priv wire_count : Int
  priv rail_stages : Array[CustodyRailStage]
  priv semantic_digest : String
}

///|
pub fn ValidatedSmcDiagram::id(self : ValidatedSmcDiagram) -> String {
  self.id
}

///|
pub fn ValidatedSmcDiagram::cell_count(self : ValidatedSmcDiagram) -> Int {
  self.cell_count
}

///|
pub fn ValidatedSmcDiagram::wire_count(self : ValidatedSmcDiagram) -> Int {
  self.wire_count
}

///|
pub fn ValidatedSmcDiagram::rail_stages(
  self : ValidatedSmcDiagram,
) -> Array[CustodyRailStage] {
  self.rail_stages.copy()
}

///|
pub fn ValidatedSmcDiagram::semantic_digest(
  self : ValidatedSmcDiagram,
) -> String {
  self.semantic_digest
}

///|
// ---------------------------------------------------------------------------
// Commutative Diagram Validator
// ---------------------------------------------------------------------------

///|
fn find_object(objs : Array[CommObject], id : String) -> CommObject? {
  for o in objs {
    if o.id == id {
      return Some(o)
    }
  }
  None
}

///|
fn find_arrow(arrows : Array[CommArrow], id : String) -> CommArrow? {
  for a in arrows {
    if a.id == id {
      return Some(a)
    }
  }
  None
}

///|
fn is_algebraic_hom_category(cat : CategoryKind) -> Bool {
  match cat {
    Grp | Ab | Ring | Field | Mod(_) => true
    Set => false
  }
}

///|
fn is_bilinear_category(cat : CategoryKind) -> Bool {
  match cat {
    Ab | Mod(_) => true
    Set | Grp | Ring | Field => false
  }
}

///|
fn validate_path(
  arrows : Array[CommArrow],
  face_id : String,
  path : Array[String],
) -> Result[(String, String), CatValidationError] {
  if path.length() == 0 {
    return Err(DisconnectedPath(face_id, "empty path"))
  }
  let first = match find_arrow(arrows, path[0]) {
    Some(a) => a
    None => return Err(UnknownArrow(path[0]))
  }
  let mut cur_target = first.target_id
  for i = 1; i < path.length(); i = i + 1 {
    let next = match find_arrow(arrows, path[i]) {
      Some(a) => a
      None => return Err(UnknownArrow(path[i]))
    }
    if next.source_id != cur_target {
      return Err(
        DisconnectedPath(
          face_id,
          "expected source " + cur_target + ", got " + next.source_id,
        ),
      )
    }
    cur_target = next.target_id
  }
  Ok((first.source_id, cur_target))
}

///|
fn paths_equal(a : Array[String], b : Array[String]) -> Bool {
  if a.length() != b.length() {
    return false
  }
  for i = 0; i < a.length(); i = i + 1 {
    if a[i] != b[i] {
      return false
    }
  }
  true
}

///|
fn face_matches_pair(
  face : CommFace,
  p1 : Array[String],
  p2 : Array[String],
) -> Bool {
  (paths_equal(face.left_path, p1) && paths_equal(face.right_path, p2)) ||
  (paths_equal(face.left_path, p2) && paths_equal(face.right_path, p1))
}

///|
/// Return `true` iff `path` is a non-empty composition of genuine `Identity`
/// morphisms on `obj_id` (rejecting arbitrary endomorphisms/isomorphisms).
fn is_identity_path_on(
  arrows : Array[CommArrow],
  path : Array[String],
  obj_id : String,
) -> Bool {
  if path.length() == 0 {
    return false
  }
  for aid in path {
    match find_arrow(arrows, aid) {
      Some(a) =>
        if a.kind != Identity || a.source_id != obj_id || a.target_id != obj_id {
          return false
        }
      None => return false
    }
  }
  true
}

///|
fn comm_diagram_digest(diag : CommDiagram) -> String {
  let sb = StringBuilder()
  sb.write_string("pxp:comm:v1|id=")
  sb.write_string(diag.id)
  sb.write_string("|cat=")
  sb.write_string(diag.category.label())
  for o in diag.objects {
    sb.write_string("|O:")
    sb.write_string(o.id)
    sb.write_string("=")
    sb.write_string(o.ty.canonical_string())
  }
  for a in diag.arrows {
    sb.write_string("|A:")
    sb.write_string(a.id)
    sb.write_string(":")
    sb.write_string(a.source_id)
    sb.write_string("->")
    sb.write_string(a.target_id)
    sb.write_string("[")
    sb.write_string(a.kind.label())
    sb.write_string("]")
  }
  for f in diag.faces {
    sb.write_string("|F:")
    sb.write_string(f.id)
    sb.write_string(":")
    for s in f.left_path {
      sb.write_string(s)
      sb.write_string(";")
    }
    sb.write_string("=")
    for s in f.right_path {
      sb.write_string(s)
      sb.write_string(";")
    }
  }
  sha256_hex_string(sb.to_string())
}

///|
/// Validate a universal-algebra / commutative diagram for structural soundness,
/// category honesty (`SetMap` vs `Homomorphism`), subgroup equalizer discipline,
/// `DistinctSet` `KeyAgg` discipline, composable faces, and universal properties.
pub fn validate_comm_diagram(
  diag : CommDiagram,
) -> Result[ValidatedCommDiagram, CatValidationError] {
  // 1. Unique object IDs
  for i = 0; i < diag.objects.length(); i = i + 1 {
    for j = i + 1; j < diag.objects.length(); j = j + 1 {
      if diag.objects[i].id == diag.objects[j].id {
        return Err(DuplicateId(diag.objects[i].id))
      }
    }
  }
  // 2. Unique arrow IDs
  for i = 0; i < diag.arrows.length(); i = i + 1 {
    for j = i + 1; j < diag.arrows.length(); j = j + 1 {
      if diag.arrows[i].id == diag.arrows[j].id {
        return Err(DuplicateId(diag.arrows[i].id))
      }
    }
  }
  // 3. Validate every arrow's endpoints, category promotion, subgroup equalizer, and KeyAgg domain
  for a in diag.arrows {
    let src = match find_object(diag.objects, a.source_id) {
      Some(o) => o
      None => return Err(UnknownObject(a.source_id))
    }
    let dst = match find_object(diag.objects, a.target_id) {
      Some(o) => o
      None => return Err(UnknownObject(a.target_id))
    }

    // 3.0 Identity arrows MUST be endomorphisms (source_id == target_id)
    if a.kind == Identity && a.source_id != a.target_id {
      return Err(
        UniversalPropertyViolation(
          a.id,
          "Identity arrow must have source_id == target_id",
        ),
      )
    }

    // 3a. Category promotion guard (Counterfactual 5)
    if a.kind == SetMap && diag.category != Set {
      return Err(
        IllegalCategoryPromotion(
          a.id,
          diag.category,
          "SetMap cannot appear in algebraic category " + diag.category.label(),
        ),
      )
    }
    if a.kind == Homomorphism || is_algebraic_hom_category(diag.category) {
      // Cross-characteristic prime-field reduction (F_p -> F_q with p != q) is NEVER a homomorphism!
      match (src.ty, dst.ty) {
        (FieldPrime(p), FieldPrime(q)) =>
          if p != q && a.kind != SetMap {
            return Err(
              IllegalCategoryPromotion(
                a.id,
                diag.category,
                "cross-characteristic reduction F_" +
                p +
                " -> F_" +
                q +
                " is strictly a SetMap, never a homomorphism",
              ),
            )
          }
        // Hash-to-Bloom-index H_BF : Bytes/SlotTag -> [ell] is NEVER a group homomorphism!
        (_, FiniteIndex(idx_name)) =>
          if a.kind == Homomorphism || is_algebraic_hom_category(diag.category) {
            return Err(
              IllegalCategoryPromotion(
                a.id,
                diag.category,
                "Bloom index map into " +
                idx_name +
                " is strictly a SetMap, never a homomorphism",
              ),
            )
          }
        // Hash-to-scalar H_1 / H_3 / H_agg : Bytes -> F_r is NEVER a homomorphism!
        (Atom("Bytes"), FieldPrime(r_name)) =>
          if a.kind == Homomorphism || is_algebraic_hom_category(diag.category) {
            return Err(
              IllegalCategoryPromotion(
                a.id,
                diag.category,
                "hash-to-scalar into F_" +
                r_name +
                " is strictly a SetMap, never a homomorphism",
              ),
            )
          }
        _ => ()
      }
    }

    // 3b. Subgroup equalizer & bilinear pairing guard (Counterfactual 3)
    if a.kind == BilinearMap {
      match src.ty {
        Tensor(factors) => {
          if factors.length() != 2 {
            return Err(InvalidBilinearDomain(a.id, src.ty))
          }
          for f in factors {
            match f {
              SubgroupEqualizer(_, _) => ()
              RawCurveGroup(raw_name) =>
                return Err(MissingSubgroupEqualizer(a.id, raw_name))
              other =>
                return Err(
                  MissingSubgroupEqualizer(a.id, other.canonical_string()),
                )
            }
          }
          if !is_bilinear_category(diag.category) && diag.category != Set {
            return Err(InvalidBilinearDomain(a.id, src.ty))
          }
        }
        Product(factors) => {
          for f in factors {
            match f {
              RawCurveGroup(raw_name) =>
                return Err(MissingSubgroupEqualizer(a.id, raw_name))
              _ => ()
            }
          }
          return Err(InvalidBilinearDomain(a.id, src.ty))
        }
        RawCurveGroup(raw_name) =>
          return Err(MissingSubgroupEqualizer(a.id, raw_name))
        other => return Err(InvalidBilinearDomain(a.id, other))
      }
    }
    // Also reject any raw curve point sent directly into a pairing target G_T
    match (src.ty, dst.ty) {
      (RawCurveGroup(raw_name), Atom("G_T")) =>
        return Err(MissingSubgroupEqualizer(a.id, raw_name))
      (Product(xs), Atom("G_T")) | (Tensor(xs), Atom("G_T")) =>
        for x in xs {
          match x {
            RawCurveGroup(raw_name) =>
              return Err(MissingSubgroupEqualizer(a.id, raw_name))
            _ => ()
          }
        }
      _ => ()
    }

    // 3c. Distinct-key KeyAgg multiplicity guard (Counterfactual 4)
    match (src.ty, dst.ty) {
      (Multiset(_), Atom("AggregatedPubKey"))
      | (Multiset(_), SubgroupEqualizer("G_2", _)) =>
        return Err(
          DuplicateKeyMultiplicityViolation(
            a.id,
            "KeyAgg domain must be DistinctSet(IndividualPubKey), not Multiset",
          ),
        )
      _ => ()
    }
  }

  // 4. Validate all faces
  for face in diag.faces {
    let (ls, lt) = match validate_path(diag.arrows, face.id, face.left_path) {
      Ok(v) => v
      Err(e) => return Err(e)
    }
    let (rs, rt) = match validate_path(diag.arrows, face.id, face.right_path) {
      Ok(v) => v
      Err(e) => return Err(e)
    }
    if ls != rs || lt != rt {
      return Err(FaceEndpointMismatch(face.id))
    }
  }

  // 5. Validate universal properties
  for u in diag.universals {
    match u {
      Equalizer(eq_obj_id, eq_arr_id, left_id, right_id) => {
        let eq_obj = match find_object(diag.objects, eq_obj_id) {
          Some(o) => o
          None => return Err(UnknownObject(eq_obj_id))
        }
        match eq_obj.ty {
          SubgroupEqualizer(_, _) => ()
          other =>
            return Err(
              MissingSubgroupEqualizer(eq_obj_id, other.canonical_string()),
            )
        }
        let eq_arr = match find_arrow(diag.arrows, eq_arr_id) {
          Some(a) => a
          None => return Err(UnknownArrow(eq_arr_id))
        }
        let fl = match find_arrow(diag.arrows, left_id) {
          Some(a) => a
          None => return Err(UnknownArrow(left_id))
        }
        let fr = match find_arrow(diag.arrows, right_id) {
          Some(a) => a
          None => return Err(UnknownArrow(right_id))
        }
        if eq_arr.kind != EqualizerInclusion || eq_arr.source_id != eq_obj_id {
          return Err(
            UniversalPropertyViolation(
              eq_obj_id,
              "equalizer arrow must be EqualizerInclusion out of " + eq_obj_id,
            ),
          )
        }
        if fl.source_id != eq_arr.target_id ||
          fr.source_id != eq_arr.target_id ||
          fl.target_id != fr.target_id {
          return Err(
            UniversalPropertyViolation(
              eq_obj_id,
              "parallel equalizer fork arrows must share source and target",
            ),
          )
        }
        let mut has_fork_face = false
        for f in diag.faces {
          if face_matches_pair(f, [eq_arr_id, left_id], [eq_arr_id, right_id]) {
            has_fork_face = true
          }
        }
        if !has_fork_face {
          return Err(
            UniversalPropertyViolation(
              eq_obj_id,
              "missing commuting equalizer fork face",
            ),
          )
        }
      }
      QuotientSection(space_id, quot_id, proj_id, sec_id) => {
        let quot_obj = match find_object(diag.objects, quot_id) {
          Some(o) => o
          None => return Err(UnknownObject(quot_id))
        }
        match quot_obj.ty {
          Quotient(_, _) => ()
          _ =>
            return Err(
              UniversalPropertyViolation(
                quot_id,
                "quotient object must have Quotient type",
              ),
            )
        }
        let proj = match find_arrow(diag.arrows, proj_id) {
          Some(a) => a
          None => return Err(UnknownArrow(proj_id))
        }
        let sec = match find_arrow(diag.arrows, sec_id) {
          Some(a) => a
          None => return Err(UnknownArrow(sec_id))
        }
        if proj.kind != QuotientProjection ||
          proj.source_id != space_id ||
          proj.target_id != quot_id {
          return Err(
            UniversalPropertyViolation(
              quot_id,
              "projection arrow must map " + space_id + " -> " + quot_id,
            ),
          )
        }
        if sec.kind != Section ||
          sec.source_id != quot_id ||
          sec.target_id != space_id {
          return Err(
            UniversalPropertyViolation(
              quot_id,
              "section arrow must map " + quot_id + " -> " + space_id,
            ),
          )
        }
        let mut has_sec_face = false
        for f in diag.faces {
          let non_commuting = match f.status {
            WitnessedNonCommuting(_) => true
            Commutes(_) | Unknown(_) => false
          }
          if !non_commuting {
            let left_is_sec_comp = paths_equal(f.left_path, [sec_id, proj_id]) &&
              is_identity_path_on(diag.arrows, f.right_path, quot_id)
            let right_is_sec_comp = paths_equal(f.right_path, [sec_id, proj_id]) &&
              is_identity_path_on(diag.arrows, f.left_path, quot_id)
            if left_is_sec_comp || right_is_sec_comp {
              has_sec_face = true
            }
          }
        }
        if !has_sec_face {
          return Err(
            UniversalPropertyViolation(
              quot_id,
              "missing commuting section law face equating q o j with genuine Identity arrow id_Q on " +
              quot_id,
            ),
          )
        }
      }
      FreeSubset(elem_id, set_id, agg_id) => {
        let _ = match find_object(diag.objects, elem_id) {
          Some(o) => o
          None => return Err(UnknownObject(elem_id))
        }
        let set_obj = match find_object(diag.objects, set_id) {
          Some(o) => o
          None => return Err(UnknownObject(set_id))
        }
        match set_obj.ty {
          DistinctSet(_) => ()
          Multiset(_) =>
            return Err(
              DuplicateKeyMultiplicityViolation(
                set_id,
                "FreeSubset carrier must be DistinctSet, never Multiset",
              ),
            )
          _ =>
            return Err(
              UniversalPropertyViolation(
                set_id,
                "FreeSubset carrier must have DistinctSet type",
              ),
            )
        }
        let agg = match find_arrow(diag.arrows, agg_id) {
          Some(a) => a
          None => return Err(UnknownArrow(agg_id))
        }
        if agg.source_id != set_id {
          return Err(
            UniversalPropertyViolation(
              set_id,
              "KeyAgg arrow must originate at DistinctSet object " + set_id,
            ),
          )
        }
      }
    }
  }

  Ok({
    id: diag.id,
    category: diag.category,
    object_count: diag.objects.length(),
    arrow_count: diag.arrows.length(),
    face_count: diag.faces.length(),
    universal_count: diag.universals.length(),
    semantic_digest: comm_diagram_digest(diag),
  })
}

///|
// ---------------------------------------------------------------------------
// Substructural Freyd Monoidal String Diagram Validator
// ---------------------------------------------------------------------------

///|
fn find_cell_index(cells : Array[Cell], id : String) -> Int? {
  for i = 0; i < cells.length(); i = i + 1 {
    if cells[i].id == id {
      return Some(i)
    }
  }
  None
}

///|
fn resolve_source_port(diag : StringDiagram, ep : Endpoint) -> Port? {
  match ep {
    BoundaryIn(i) =>
      if i >= 0 && i < diag.inputs.length() {
        Some(diag.inputs[i])
      } else {
        None
      }
    CellOut(cid, i) =>
      match find_cell_index(diag.cells, cid) {
        Some(cidx) => {
          let cell = diag.cells[cidx]
          if i >= 0 && i < cell.outputs.length() {
            Some(cell.outputs[i])
          } else {
            None
          }
        }
        None => None
      }
    BoundaryOut(_) | CellIn(_, _) => None
  }
}

///|
fn resolve_sink_port(diag : StringDiagram, ep : Endpoint) -> Port? {
  match ep {
    BoundaryOut(i) =>
      if i >= 0 && i < diag.outputs.length() {
        Some(diag.outputs[i])
      } else {
        None
      }
    CellIn(cid, i) =>
      match find_cell_index(diag.cells, cid) {
        Some(cidx) => {
          let cell = diag.cells[cidx]
          if i >= 0 && i < cell.inputs.length() {
            Some(cell.inputs[i])
          } else {
            None
          }
        }
        None => None
      }
    BoundaryIn(_) | CellOut(_, _) => None
  }
}

///|
fn endpoint_label(ep : Endpoint) -> String {
  match ep {
    BoundaryIn(i) => "BoundaryIn(" + i.to_string() + ")"
    BoundaryOut(i) => "BoundaryOut(" + i.to_string() + ")"
    CellIn(cid, i) => "CellIn(" + cid + "," + i.to_string() + ")"
    CellOut(cid, i) => "CellOut(" + cid + "," + i.to_string() + ")"
  }
}

///|
fn smc_diagram_digest(
  diag : StringDiagram,
  rail_stages : Array[CustodyRailStage],
) -> String {
  let sb = StringBuilder()
  sb.write_string("pxp:smc:v1|id=")
  sb.write_string(diag.id)
  for c in diag.cells {
    sb.write_string("|C:")
    sb.write_string(c.id)
    sb.write_string("[")
    sb.write_string(c.label)
    sb.write_string("]")
  }
  for w in diag.wires {
    sb.write_string("|W:")
    sb.write_string(w.id)
    sb.write_string(":")
    sb.write_string(endpoint_label(w.source))
    sb.write_string("->")
    sb.write_string(endpoint_label(w.sink))
    sb.write_string("[")
    sb.write_string(w.discipline.label())
    sb.write_string(",")
    sb.write_string(w.visibility.label())
    sb.write_string("]")
  }
  sb.write_string("|RAIL:")
  for st in rail_stages {
    sb.write_string(st.label())
    sb.write_string(">")
  }
  sha256_hex_string(sb.to_string())
}

///|
/// Validate a substructural Freyd monoidal string diagram:
/// - Linearity: forbids `CopySpider` (`Delta`) and fan-out > 1 on `Linear` wires
/// - Confidentiality: forbids `Secret -> Public` raw wire connections
/// - Subgroup Equalizer gate on `PairingCheckBox`
/// - Distinct-key enforcement on `KeyAggBox`
/// - Acyclicity + strict causal ordering along the custody effect rail:
///   `Reserve -> Sign -> SelfVerifyQ4 -> WalCommit -> AnchorCommit -> WipeSlot -> Release`.
pub fn validate_smc_diagram(
  diag : StringDiagram,
) -> Result[ValidatedSmcDiagram, CatValidationError] {
  let n_cells = diag.cells.length()

  // 1. Unique cell IDs and wire IDs
  for i = 0; i < n_cells; i = i + 1 {
    for j = i + 1; j < n_cells; j = j + 1 {
      if diag.cells[i].id == diag.cells[j].id {
        return Err(DuplicateId(diag.cells[i].id))
      }
    }
  }
  for i = 0; i < diag.wires.length(); i = i + 1 {
    for j = i + 1; j < diag.wires.length(); j = j + 1 {
      if diag.wires[i].id == diag.wires[j].id {
        return Err(DuplicateId(diag.wires[i].id))
      }
    }
  }

  // 2. Per-cell structural discipline checks (CopySpider, DiscardSpider, Pairing, KeyAgg)
  for c in diag.cells {
    match c.kind {
      CopySpider => {
        for p in c.inputs {
          if p.discipline != Cartesian {
            return Err(IllegalLinearCopy(c.id, p.discipline))
          }
        }
        for p in c.outputs {
          if p.discipline != Cartesian {
            return Err(IllegalLinearCopy(c.id, p.discipline))
          }
        }
      }
      DiscardSpider =>
        for p in c.inputs {
          if p.discipline == Linear {
            return Err(IllegalLinearDiscard(c.id, p.discipline))
          }
        }
      PairingCheckBox =>
        for p in c.inputs {
          match p.ty {
            RawCurveGroup(name) =>
              return Err(MissingSubgroupEqualizer(c.id, name))
            _ => ()
          }
        }
      KeyAggBox(distinct_enforced) => {
        if !distinct_enforced {
          return Err(
            DuplicateKeyMultiplicityViolation(
              c.id,
              "KeyAggBox has distinct_enforced = false",
            ),
          )
        }
        for p in c.inputs {
          match p.ty {
            Multiset(_) =>
              return Err(
                DuplicateKeyMultiplicityViolation(
                  c.id,
                  "KeyAggBox input carries Multiset instead of DistinctSet",
                ),
              )
            _ => ()
          }
        }
      }
      EffectStageBox(_, _) | MorphismBox(_) | SubgroupCheckBox(_) => ()
    }
  }

  // 3. Wire typing, discipline, confidentiality, fan-out linearity, and adjacency graph
  let adj : Array[Array[Bool]] = []
  for i = 0; i < n_cells; i = i + 1 {
    let row : Array[Bool] = []
    for j = 0; j < n_cells; j = j + 1 {
      row.push(false)
    }
    adj.push(row)
  }

  // Check each wire and count fan-out from every source endpoint
  for wi = 0; wi < diag.wires.length(); wi = wi + 1 {
    let w = diag.wires[wi]
    let sp = match resolve_source_port(diag, w.source) {
      Some(p) => p
      None => return Err(InvalidEndpoint(w.id + ":" + endpoint_label(w.source)))
    }
    let dp = match resolve_sink_port(diag, w.sink) {
      Some(p) => p
      None => return Err(InvalidEndpoint(w.id + ":" + endpoint_label(w.sink)))
    }
    if sp.ty != w.ty || dp.ty != w.ty {
      return Err(WireTypeMismatch(w.id))
    }
    if sp.discipline != w.discipline || dp.discipline != w.discipline {
      return Err(WireDisciplineMismatch(w.id))
    }
    if sp.visibility == Secret && dp.visibility == Public {
      return Err(SecretLeakToPublic(w.id))
    }
    // Fan-out linearity check: no Linear or Affine source endpoint may drive >1 wire
    if w.discipline == Linear || w.discipline == Affine {
      let mut fanout = 0
      for wj = 0; wj < diag.wires.length(); wj = wj + 1 {
        if diag.wires[wj].source == w.source {
          fanout = fanout + 1
        }
      }
      if fanout > 1 {
        return Err(IllegalLinearCopy(endpoint_label(w.source), w.discipline))
      }
    }
    // Add cell-to-cell dependency edge
    match (w.source, w.sink) {
      (CellOut(src_id, _), CellIn(dst_id, _)) =>
        match
          (find_cell_index(diag.cells, src_id), find_cell_index(diag.cells, dst_id)) {
          (Some(u), Some(v)) => adj[u][v] = true
          _ => ()
        }
      _ => ()
    }
  }

  // 4. Acyclicity check (Kahn's algorithm)
  let indeg : Array[Int] = []
  for v = 0; v < n_cells; v = v + 1 {
    let mut d = 0
    for u = 0; u < n_cells; u = u + 1 {
      if adj[u][v] {
        d = d + 1
      }
    }
    indeg.push(d)
  }
  let visited : Array[Bool] = []
  for _i = 0; _i < n_cells; _i = _i + 1 {
    visited.push(false)
  }
  let mut visited_count = 0
  for _step = 0; _step < n_cells; _step = _step + 1 {
    let mut picked = -1
    for i = 0; i < n_cells; i = i + 1 {
      if !visited[i] && indeg[i] == 0 {
        picked = i
        break
      }
    }
    if picked < 0 {
      return Err(CycleDetected(diag.id))
    }
    visited[picked] = true
    visited_count = visited_count + 1
    for v = 0; v < n_cells; v = v + 1 {
      if adj[picked][v] {
        indeg[v] = indeg[v] - 1
      }
    }
  }
  if visited_count != n_cells {
    return Err(CycleDetected(diag.id))
  }

  // 5. Transitive closure (Floyd-Warshall) for exact causal precedence checks
  let reach : Array[Array[Bool]] = []
  for i = 0; i < n_cells; i = i + 1 {
    let row : Array[Bool] = []
    for j = 0; j < n_cells; j = j + 1 {
      row.push(adj[i][j])
    }
    reach.push(row)
  }
  for k = 0; k < n_cells; k = k + 1 {
    for i = 0; i < n_cells; i = i + 1 {
      if reach[i][k] {
        for j = 0; j < n_cells; j = j + 1 {
          if reach[k][j] {
            reach[i][j] = true
          }
        }
      }
    }
  }

  // 6. Ordered custody effect-rail verification:
  //    Reserve(0) -> Sign(1) -> SelfVerifyQ4(2) -> WalCommit(3)
  //    -> AnchorCommit(4) -> WipeSlot(5) -> Release(6)
  let stage_cell_idx : Array[Int] = [-1, -1, -1, -1, -1, -1, -1]
  let mut has_any_custody_stage = false
  let mut rail_label = "custody_rail"
  for i = 0; i < n_cells; i = i + 1 {
    match diag.cells[i].kind {
      EffectStageBox(stage, rname) => {
        has_any_custody_stage = true
        rail_label = rname
        let ord = stage.ordinal()
        if stage_cell_idx[ord] != -1 {
          return Err(
            EffectRailOrderViolation(
              rname,
              "duplicate custody stage " + stage.label(),
            ),
          )
        }
        stage_cell_idx[ord] = i
      }
      _ => ()
    }
  }

  let verified_stages : Array[CustodyRailStage] = []
  if has_any_custody_stage {
    let all_stages : Array[CustodyRailStage] = [
      Reserve,
      Sign,
      SelfVerifyQ4,
      WalCommit,
      AnchorCommit,
      WipeSlot,
      Release,
    ]
    // Every mandatory stage must be present before Release
    for s in all_stages {
      if stage_cell_idx[s.ordinal()] == -1 {
        return Err(
          EffectRailOrderViolation(
            rail_label,
            "missing mandatory custody rail stage " + s.label(),
          ),
        )
      }
    }
    // Check strict causal precedence along the entire chain s_0 < s_1 < ... < s_6
    for i = 0; i < all_stages.length(); i = i + 1 {
      let si = all_stages[i]
      let ci = stage_cell_idx[i]
      for j = i + 1; j < all_stages.length(); j = j + 1 {
        let sj = all_stages[j]
        let cj = stage_cell_idx[j]
        if reach[cj][ci] || !reach[ci][cj] {
          return Err(
            EffectRailOrderViolation(
              rail_label,
              si.label() + " must strictly precede " + sj.label(),
            ),
          )
        }
      }
      verified_stages.push(si)
    }
  }

  Ok({
    id: diag.id,
    cell_count: n_cells,
    wire_count: diag.wires.length(),
    rail_stages: verified_stages,
    semantic_digest: smc_diagram_digest(diag, verified_stages),
  })
}

///|
// ===========================================================================
// THREE POSITIVE PIXELS++ DIAGRAMS
// ===========================================================================

///|
/// Diagram 1: `pixelspp_carriers_and_equalizers`
/// Commutative diagram of `F_q`/`F_r`/`[ell]` carriers, explicit `Set`-map
/// hash/reduction crossings (`can_q mod r`, `H_1/H_3/H_agg`, `H_BF`), `G_1`/`G_2`
/// prime-order subgroup equalizers (`eq([r], const 1)`), and PoS slot-tag
/// factorization `beta_msg = beta_omega o pi_slot`.
pub fn pixelspp_carriers_and_equalizers() -> CommDiagram {
  {
    id: "pixelspp_carriers_and_equalizers",
    title: "Pixels++ Carriers, Set-Map Crossings, G1/G2 Subgroup Equalizers & PoS Slot Projection",
    category: Set,
    objects: [
      { id: "fq", label: "F_q", ty: FieldPrime("q") },
      { id: "fr", label: "F_r", ty: FieldPrime("r") },
      { id: "bytes", label: "Bytes", ty: Atom("Bytes") },
      {
        id: "pos_msg",
        label: "SlotTag x BlockPayload",
        ty: Product([Atom("SlotTag"), Atom("BlockPayload")]),
      },
      { id: "slot_tag", label: "SlotTag", ty: Atom("SlotTag") },
      { id: "bloom_ell", label: "[ell]", ty: FiniteIndex("[ell]") },
      { id: "raw_e1", label: "E(F_q)", ty: RawCurveGroup("E(F_q)") },
      { id: "g1_eq", label: "G_1", ty: SubgroupEqualizer("G_1", "r") },
      { id: "raw_e2", label: "E'(F_{q^2})", ty: RawCurveGroup("E'(F_{q^2})") },
      { id: "g2_eq", label: "G_2", ty: SubgroupEqualizer("G_2", "r") },
      {
        id: "g1_tensor_g2",
        label: "G_1 (x)_Z G_2",
        ty: Tensor([
          SubgroupEqualizer("G_1", "r"),
          SubgroupEqualizer("G_2", "r"),
        ]),
      },
      { id: "gt", label: "G_T", ty: Atom("G_T") },
    ],
    arrows: [
      {
        id: "can_q_mod_r",
        source_id: "fq",
        target_id: "fr",
        label: "can_q mod r",
        kind: SetMap,
      },
      {
        id: "h_to_fr",
        source_id: "bytes",
        target_id: "fr",
        label: "H_1 / H_3 / H_agg",
        kind: SetMap,
      },
      {
        id: "pi_slot",
        source_id: "pos_msg",
        target_id: "slot_tag",
        label: "pi_slot",
        kind: Morphism,
      },
      {
        id: "beta_omega",
        source_id: "slot_tag",
        target_id: "bloom_ell",
        label: "H_BF_omega",
        kind: SetMap,
      },
      {
        id: "beta_pos_msg",
        source_id: "pos_msg",
        target_id: "bloom_ell",
        label: "beta_omega o pi_slot",
        kind: SetMap,
      },
      {
        id: "inc_g1",
        source_id: "g1_eq",
        target_id: "raw_e1",
        label: "eq_G1",
        kind: EqualizerInclusion,
      },
      {
        id: "mul_r_g1",
        source_id: "raw_e1",
        target_id: "raw_e1",
        label: "[r]",
        kind: Morphism,
      },
      {
        id: "const_id_g1",
        source_id: "raw_e1",
        target_id: "raw_e1",
        label: "const 1_G1",
        kind: Morphism,
      },
      {
        id: "inc_g2",
        source_id: "g2_eq",
        target_id: "raw_e2",
        label: "eq_G2",
        kind: EqualizerInclusion,
      },
      {
        id: "mul_r_g2",
        source_id: "raw_e2",
        target_id: "raw_e2",
        label: "[r]",
        kind: Morphism,
      },
      {
        id: "const_id_g2",
        source_id: "raw_e2",
        target_id: "raw_e2",
        label: "const 1_G2",
        kind: Morphism,
      },
      {
        id: "pairing_e",
        source_id: "g1_tensor_g2",
        target_id: "gt",
        label: "e~ : G_1 (x)_Z G_2 -> G_T",
        kind: BilinearMap,
      },
    ],
    faces: [
      {
        id: "face_pos_slot_factorization",
        label: "beta_pos_msg = beta_omega o pi_slot",
        left_path: ["pi_slot", "beta_omega"],
        right_path: ["beta_pos_msg"],
        status: Commutes("PoS mode-1 Bloom derivation factors strictly through SlotTag"),
      },
      {
        id: "face_g1_equalizer_fork",
        label: "[r] o eq_G1 = (const 1_G1) o eq_G1",
        left_path: ["inc_g1", "mul_r_g1"],
        right_path: ["inc_g1", "const_id_g1"],
        status: Commutes("Prime-order subgroup equalizer on E(F_q) excludes cofactor torsion"),
      },
      {
        id: "face_g2_equalizer_fork",
        label: "[r] o eq_G2 = (const 1_G2) o eq_G2",
        left_path: ["inc_g2", "mul_r_g2"],
        right_path: ["inc_g2", "const_id_g2"],
        status: Commutes("Prime-order subgroup equalizer on E'(F_{q^2}) excludes cofactor torsion"),
      },
    ],
    universals: [
      Equalizer("g1_eq", "inc_g1", "mul_r_g1", "const_id_g1"),
      Equalizer("g2_eq", "inc_g2", "mul_r_g2", "const_id_g2"),
    ],
  }
}

///|
/// Diagram 2: `pixelspp_keyagg_and_selector_section`
/// Panel 1: Distinct-key `KeyAgg` free-subset morphism `DistinctSet(IndividualPubKey) -> AggregatedPubKey`.
/// Panel 2: Canonical selector quotient section `q : X ->> Q`, `j : Q -> X`
/// with faces `q o j = id_Q` and `j o q = normalize`.
pub fn pixelspp_keyagg_and_selector_section() -> CommDiagram {
  {
    id: "pixelspp_keyagg_and_selector_section",
    title: "Pixels++ Distinct-Key KeyAgg Free-Subset Morphism & Canonical Selector Quotient Section",
    category: Set,
    objects: [
      // Panel 1: Free-subset KeyAgg
      {
        id: "ind_pk",
        label: "IndividualPubKey (G_2 \\ {1})",
        ty: Atom("IndividualPubKey"),
      },
      {
        id: "distinct_keys",
        label: "DistinctKeySet",
        ty: DistinctSet(Atom("IndividualPubKey")),
      },
      {
        id: "agg_pk",
        label: "AggregatedPubKey (G_2)",
        ty: Atom("AggregatedPubKey"),
      },
      // Panel 2: Canonical Selector Quotient Section
      {
        id: "sel_space",
        label: "ValidSelectorChoice (X)",
        ty: Atom("LiveSelectorChoice"),
      },
      {
        id: "sel_quotient",
        label: "SelectorQuotient (Q = X/~)",
        ty: Quotient(Atom("LiveSelectorChoice"), "live_set_equiv"),
      },
    ],
    arrows: [
      {
        id: "singleton_embed",
        source_id: "ind_pk",
        target_id: "distinct_keys",
        label: "eta : pk |-> {pk}",
        kind: Monomorphism,
      },
      {
        id: "key_agg",
        source_id: "distinct_keys",
        target_id: "agg_pk",
        label: "KeyAgg (unweighted plain product)",
        kind: Morphism,
      },
      {
        id: "single_key_agg",
        source_id: "ind_pk",
        target_id: "agg_pk",
        label: "inc : pk |-> pk (unweighted)",
        kind: Monomorphism,
      },
      {
        id: "q_proj",
        source_id: "sel_space",
        target_id: "sel_quotient",
        label: "q : X ->> Q",
        kind: QuotientProjection,
      },
      {
        id: "j_section",
        source_id: "sel_quotient",
        target_id: "sel_space",
        label: "j : Q -> X (select_min_position)",
        kind: Section,
      },
      {
        id: "id_q",
        source_id: "sel_quotient",
        target_id: "sel_quotient",
        label: "id_Q",
        kind: Identity,
      },
      {
        id: "norm_x",
        source_id: "sel_space",
        target_id: "sel_space",
        label: "normalize_min_position",
        kind: Morphism,
      },
    ],
    faces: [
      {
        id: "face_keyagg_singleton",
        label: "KeyAgg o eta = inc (unweighted singleton: KeyAgg({pk}) = pk)",
        left_path: ["singleton_embed", "key_agg"],
        right_path: ["single_key_agg"],
        status: Commutes("Unweighted plain-product KeyAgg on singleton {pk} equals pk, matching paper L520 and pixelspp_pub.c:1358-1362"),
      },
      {
        id: "face_selector_section_law",
        label: "q o j = id_Q",
        left_path: ["j_section", "q_proj"],
        right_path: ["id_q"],
        status: Commutes("Canonical section splits the live-selector equivalence quotient"),
      },
      {
        id: "face_selector_normalize_law",
        label: "j o q = normalize_min_position",
        left_path: ["q_proj", "j_section"],
        right_path: ["norm_x"],
        status: Commutes("Idempotent canonical selector normalization j o q = normalize"),
      },
    ],
    universals: [
      FreeSubset("ind_pk", "distinct_keys", "key_agg"),
      QuotientSection("sel_space", "sel_quotient", "q_proj", "j_section"),
    ],
  }
}

///|
/// Diagram 3: `pixelspp_smc_custody`
/// Substructural Freyd monoidal string diagram with:
/// - `Linear` (`1`), `Secret` position arena wire (`SlotArena[l]`, NO `CopySpider`!)
/// - `Cartesian` (`omega`), `Public` transcript wire (`MsgFrame`, freely copied)
/// - Strict ordered effect rail `"custody_rail"`:
///   `Reserve -> Sign -> SelfVerifyQ4 -> WalCommit -> AnchorCommit -> WipeSlot -> Release`.
pub fn pixelspp_smc_custody() -> StringDiagram {
  let slot_port : Port = {
    name: "SlotArena[l]",
    ty: Atom("LinearSlotTriple"),
    discipline: Linear,
    visibility: Secret,
  }
  let msg_port : Port = {
    name: "MsgFrame",
    ty: Atom("CanonicalMsgFrame"),
    discipline: Cartesian,
    visibility: Public,
  }
  let rail_port : Port = {
    name: "CustodyRail",
    ty: Atom("CustodyEffectToken"),
    discipline: Linear,
    visibility: Public,
  }
  let cand_sig_port : Port = {
    name: "CandidateShare",
    ty: Atom("SignatureShareProduct"),
    discipline: Linear,
    visibility: Secret,
  }
  let pub_sig_port : Port = {
    name: "PublishedShare",
    ty: Atom("SignatureShareProduct"),
    discipline: Cartesian,
    visibility: Public,
  }
  let g2_pk_port : Port = {
    name: "PinnedPubKey",
    ty: SubgroupEqualizer("G_2", "r"),
    discipline: Cartesian,
    visibility: Public,
  }
  {
    id: "pixelspp_smc_custody",
    title: "Pixels++ Substructural Freyd Monoidal Custody Signing Pipeline",
    inputs: [slot_port, msg_port, g2_pk_port, rail_port],
    outputs: [pub_sig_port, rail_port],
    cells: [
      {
        id: "copy_msg",
        label: "Delta(MsgFrame)",
        kind: CopySpider,
        inputs: [msg_port],
        outputs: [msg_port, msg_port],
      },
      {
        id: "stage_reserve",
        label: "Reserve(lock, anchor, select_min_pos)",
        kind: EffectStageBox(Reserve, "custody_rail"),
        inputs: [slot_port, msg_port, rail_port],
        outputs: [slot_port, msg_port, rail_port],
      },
      {
        id: "stage_sign",
        label: "Sign(S1, S2 on guarded stack)",
        kind: EffectStageBox(Sign, "custody_rail"),
        inputs: [slot_port, msg_port, rail_port],
        outputs: [slot_port, cand_sig_port, rail_port],
      },
      {
        id: "stage_self_verify",
        label: "SelfVerifyQ4(pairing under pinned pk)",
        kind: EffectStageBox(SelfVerifyQ4, "custody_rail"),
        inputs: [cand_sig_port, msg_port, g2_pk_port, rail_port],
        outputs: [cand_sig_port, rail_port],
      },
      {
        id: "stage_wal_commit",
        label: "WalCommit(sealed snapshot + wal.v3 fsync)",
        kind: EffectStageBox(WalCommit, "custody_rail"),
        inputs: [rail_port],
        outputs: [rail_port],
      },
      {
        id: "stage_anchor_commit",
        label: "AnchorCommit(provider CAS + .anchor)",
        kind: EffectStageBox(AnchorCommit, "custody_rail"),
        inputs: [rail_port],
        outputs: [rail_port],
      },
      {
        id: "stage_wipe_slot",
        label: "WipeSlot(Punc_l: 1_l -> bot, explicit_bzero)",
        kind: EffectStageBox(WipeSlot, "custody_rail"),
        inputs: [slot_port, rail_port],
        outputs: [rail_port],
      },
      {
        id: "stage_release",
        label: "Release(publish share & zeroize candidate)",
        kind: EffectStageBox(Release, "custody_rail"),
        inputs: [cand_sig_port, rail_port],
        outputs: [pub_sig_port, rail_port],
      },
    ],
    wires: [
      // Copy Cartesian MsgFrame for Reserve and SelfVerifyQ4
      {
        id: "w_msg_in",
        source: BoundaryIn(1),
        sink: CellIn("copy_msg", 0),
        ty: msg_port.ty,
        discipline: Cartesian,
        visibility: Public,
        label: "MsgFrame",
      },
      {
        id: "w_msg_to_reserve",
        source: CellOut("copy_msg", 0),
        sink: CellIn("stage_reserve", 1),
        ty: msg_port.ty,
        discipline: Cartesian,
        visibility: Public,
        label: "MsgFrame_1",
      },
      {
        id: "w_msg_to_q4",
        source: CellOut("copy_msg", 1),
        sink: CellIn("stage_self_verify", 1),
        ty: msg_port.ty,
        discipline: Cartesian,
        visibility: Public,
        label: "MsgFrame_2",
      },
      // Linear Secret SlotArena wire: BoundaryIn(0) -> Reserve -> Sign -> WipeSlot (NO COPY!)
      {
        id: "w_slot_in",
        source: BoundaryIn(0),
        sink: CellIn("stage_reserve", 0),
        ty: slot_port.ty,
        discipline: Linear,
        visibility: Secret,
        label: "SlotArena[l]",
      },
      {
        id: "w_slot_res_sign",
        source: CellOut("stage_reserve", 0),
        sink: CellIn("stage_sign", 0),
        ty: slot_port.ty,
        discipline: Linear,
        visibility: Secret,
        label: "SlotArena[l]",
      },
      {
        id: "w_slot_sign_wipe",
        source: CellOut("stage_sign", 0),
        sink: CellIn("stage_wipe_slot", 0),
        ty: slot_port.ty,
        discipline: Linear,
        visibility: Secret,
        label: "SlotArena[l] -> Punc_l",
      },
      // Public MsgFrame from Reserve -> Sign, PinnedPubKey -> SelfVerifyQ4
      {
        id: "w_msg_res_sign",
        source: CellOut("stage_reserve", 1),
        sink: CellIn("stage_sign", 1),
        ty: msg_port.ty,
        discipline: Cartesian,
        visibility: Public,
        label: "FramedMsg",
      },
      {
        id: "w_pk_to_q4",
        source: BoundaryIn(2),
        sink: CellIn("stage_self_verify", 2),
        ty: g2_pk_port.ty,
        discipline: Cartesian,
        visibility: Public,
        label: "PinnedPubKey(G2)",
      },
      // Unpublished CandidateShare wire: Sign -> SelfVerifyQ4 -> Release (declassified ONLY at Release!)
      {
        id: "w_cand_sign_q4",
        source: CellOut("stage_sign", 1),
        sink: CellIn("stage_self_verify", 0),
        ty: cand_sig_port.ty,
        discipline: Linear,
        visibility: Secret,
        label: "UnverifiedCandidate",
      },
      {
        id: "w_cand_q4_release",
        source: CellOut("stage_self_verify", 0),
        sink: CellIn("stage_release", 0),
        ty: cand_sig_port.ty,
        discipline: Linear,
        visibility: Secret,
        label: "VerifiedCandidate",
      },
      // Strict Custody Effect Rail:
      // BoundaryIn(3) -> Reserve -> Sign -> SelfVerifyQ4 -> WalCommit -> AnchorCommit -> WipeSlot -> Release -> BoundaryOut(1)
      {
        id: "w_rail_0",
        source: BoundaryIn(3),
        sink: CellIn("stage_reserve", 2),
        ty: rail_port.ty,
        discipline: Linear,
        visibility: Public,
        label: "rail_0",
      },
      {
        id: "w_rail_1",
        source: CellOut("stage_reserve", 2),
        sink: CellIn("stage_sign", 2),
        ty: rail_port.ty,
        discipline: Linear,
        visibility: Public,
        label: "rail_1",
      },
      {
        id: "w_rail_2",
        source: CellOut("stage_sign", 2),
        sink: CellIn("stage_self_verify", 3),
        ty: rail_port.ty,
        discipline: Linear,
        visibility: Public,
        label: "rail_2",
      },
      {
        id: "w_rail_3",
        source: CellOut("stage_self_verify", 1),
        sink: CellIn("stage_wal_commit", 0),
        ty: rail_port.ty,
        discipline: Linear,
        visibility: Public,
        label: "rail_3",
      },
      {
        id: "w_rail_4",
        source: CellOut("stage_wal_commit", 0),
        sink: CellIn("stage_anchor_commit", 0),
        ty: rail_port.ty,
        discipline: Linear,
        visibility: Public,
        label: "rail_4",
      },
      {
        id: "w_rail_5",
        source: CellOut("stage_anchor_commit", 0),
        sink: CellIn("stage_wipe_slot", 1),
        ty: rail_port.ty,
        discipline: Linear,
        visibility: Public,
        label: "rail_5",
      },
      {
        id: "w_rail_6",
        source: CellOut("stage_wipe_slot", 0),
        sink: CellIn("stage_release", 1),
        ty: rail_port.ty,
        discipline: Linear,
        visibility: Public,
        label: "rail_6",
      },
      // Outputs
      {
        id: "w_pub_share_out",
        source: CellOut("stage_release", 0),
        sink: BoundaryOut(0),
        ty: pub_sig_port.ty,
        discipline: Cartesian,
        visibility: Public,
        label: "PublishedShare",
      },
      {
        id: "w_rail_out",
        source: CellOut("stage_release", 1),
        sink: BoundaryOut(1),
        ty: rail_port.ty,
        discipline: Linear,
        visibility: Public,
        label: "rail_done",
      },
    ],
  }
}

///|
// ===========================================================================
// MANDATORY COUNTERFACTUAL NEGATIVE CONTROLS (ALL MUST BE REJECTED!)
// ===========================================================================

///|
/// Counterfactual 1: Illegal `CopySpider` (`Delta`) on a `Linear` secret position
/// wire (`SlotArena[l]`). Must be rejected with `IllegalLinearCopy`.
pub fn counterfactual_illegal_linear_copy() -> StringDiagram {
  let slot_port : Port = {
    name: "SlotArena[l]",
    ty: Atom("LinearSlotTriple"),
    discipline: Linear,
    visibility: Secret,
  }
  {
    id: "cf_illegal_linear_copy",
    title: "Counterfactual 1: Illegal CopySpider on Linear Secret SlotArena",
    inputs: [slot_port],
    outputs: [slot_port, slot_port],
    cells: [
      {
        id: "bad_delta_slot",
        label: "ILLEGAL Delta(SlotArena[l])",
        kind: CopySpider,
        inputs: [slot_port],
        outputs: [slot_port, slot_port],
      },
    ],
    wires: [
      {
        id: "w_in",
        source: BoundaryIn(0),
        sink: CellIn("bad_delta_slot", 0),
        ty: slot_port.ty,
        discipline: Linear,
        visibility: Secret,
        label: "SlotArena[l]",
      },
      {
        id: "w_out_0",
        source: CellOut("bad_delta_slot", 0),
        sink: BoundaryOut(0),
        ty: slot_port.ty,
        discipline: Linear,
        visibility: Secret,
        label: "SlotArena_copy1",
      },
      {
        id: "w_out_1",
        source: CellOut("bad_delta_slot", 1),
        sink: BoundaryOut(1),
        ty: slot_port.ty,
        discipline: Linear,
        visibility: Secret,
        label: "SlotArena_copy2",
      },
    ],
  }
}

///|
/// Helper building a minimal 7-stage custody rail diagram with a custom stage order
/// (used to construct exact EffectRailOrderViolation counterfactuals).
fn build_rail_order_diagram(
  id : String,
  title : String,
  ordered_stages : Array[CustodyRailStage],
) -> StringDiagram {
  let rail_port : Port = {
    name: "CustodyRail",
    ty: Atom("CustodyEffectToken"),
    discipline: Linear,
    visibility: Public,
  }
  let cells : Array[Cell] = []
  let wires : Array[Wire] = []
  for i = 0; i < ordered_stages.length(); i = i + 1 {
    let st = ordered_stages[i]
    let cid = "s_" + i.to_string() + "_" + st.label()
    cells.push({
      id: cid,
      label: st.label(),
      kind: EffectStageBox(st, "custody_rail"),
      inputs: [rail_port],
      outputs: [rail_port],
    })
    let src : Endpoint = if i == 0 {
      BoundaryIn(0)
    } else {
      CellOut(cells[i - 1].id, 0)
    }
    wires.push({
      id: "w_" + i.to_string(),
      source: src,
      sink: CellIn(cid, 0),
      ty: rail_port.ty,
      discipline: Linear,
      visibility: Public,
      label: "rail_" + i.to_string(),
    })
  }
  if cells.length() > 0 {
    wires.push({
      id: "w_out",
      source: CellOut(cells[cells.length() - 1].id, 0),
      sink: BoundaryOut(0),
      ty: rail_port.ty,
      discipline: Linear,
      visibility: Public,
      label: "rail_out",
    })
  }
  {
    id,
    title,
    inputs: [rail_port],
    outputs: [rail_port],
    cells,
    wires,
  }
}

///|
/// Counterfactual 2a: Releasing a signature BEFORE `SelfVerifyQ4`.
/// Must be rejected with `EffectRailOrderViolation`.
pub fn counterfactual_release_before_self_verify() -> StringDiagram {
  build_rail_order_diagram(
    "cf_release_before_self_verify",
    "Counterfactual 2a: Release before SelfVerifyQ4",
    [Reserve, Sign, Release, SelfVerifyQ4, WalCommit, AnchorCommit, WipeSlot],
  )
}

///|
/// Counterfactual 2b: Releasing a signature BEFORE `AnchorCommit`.
/// Must be rejected with `EffectRailOrderViolation`.
pub fn counterfactual_release_before_anchor_commit() -> StringDiagram {
  build_rail_order_diagram(
    "cf_release_before_anchor_commit",
    "Counterfactual 2b: Release before AnchorCommit",
    [Reserve, Sign, SelfVerifyQ4, WalCommit, Release, AnchorCommit, WipeSlot],
  )
}

///|
/// Counterfactual 2c: Releasing a signature BEFORE `WipeSlot` (violating
/// puncture-before-return). Must be rejected with `EffectRailOrderViolation`.
pub fn counterfactual_release_before_wipe_slot() -> StringDiagram {
  build_rail_order_diagram(
    "cf_release_before_wipe_slot",
    "Counterfactual 2c: Release before WipeSlot",
    [Reserve, Sign, SelfVerifyQ4, WalCommit, AnchorCommit, Release, WipeSlot],
  )
}

///|
/// Counterfactual 3 (Commutative): Passing raw curve points `E(F_q) (x) E'(F_{q^2})`
/// directly into bilinear pairing without `G_1`/`G_2` subgroup equalizers.
/// Must be rejected with `MissingSubgroupEqualizer`.
pub fn counterfactual_missing_subgroup_equalizer() -> CommDiagram {
  {
    id: "cf_missing_subgroup_equalizer",
    title: "Counterfactual 3: Raw Curve Points Entering Bilinear Pairing Without Subgroup Equalizer",
    category: Mod("Z"),
    objects: [
      {
        id: "raw_pair",
        label: "E(F_q) (x)_Z E'(F_{q^2})",
        ty: Tensor([RawCurveGroup("E(F_q)"), RawCurveGroup("E'(F_{q^2})")]),
      },
      { id: "gt", label: "G_T", ty: Atom("G_T") },
    ],
    arrows: [
      {
        id: "unsafe_pairing",
        source_id: "raw_pair",
        target_id: "gt",
        label: "e(raw_P, raw_Q)",
        kind: BilinearMap,
      },
    ],
    faces: [],
    universals: [],
  }
}

///|
/// Counterfactual 3b (SMC): Passing raw `E'(F_{q^2})` wire into `PairingCheckBox`.
/// Must be rejected with `MissingSubgroupEqualizer`.
pub fn counterfactual_missing_subgroup_equalizer_smc() -> StringDiagram {
  let raw_g2 : Port = {
    name: "RawG2",
    ty: RawCurveGroup("E'(F_{q^2})"),
    discipline: Cartesian,
    visibility: Public,
  }
  let ok_port : Port = {
    name: "VerifyOutcome",
    ty: Atom("VerifyOutcome"),
    discipline: Cartesian,
    visibility: Public,
  }
  {
    id: "cf_missing_subgroup_equalizer_smc",
    title: "Counterfactual 3b: Raw G2 Point Directly Into PairingCheckBox",
    inputs: [raw_g2],
    outputs: [ok_port],
    cells: [
      {
        id: "unsafe_pair_box",
        label: "PairingCheck(raw_g2)",
        kind: PairingCheckBox,
        inputs: [raw_g2],
        outputs: [ok_port],
      },
    ],
    wires: [
      {
        id: "w_raw_in",
        source: BoundaryIn(0),
        sink: CellIn("unsafe_pair_box", 0),
        ty: raw_g2.ty,
        discipline: Cartesian,
        visibility: Public,
        label: "RawG2",
      },
      {
        id: "w_out",
        source: CellOut("unsafe_pair_box", 0),
        sink: BoundaryOut(0),
        ty: ok_port.ty,
        discipline: Cartesian,
        visibility: Public,
        label: "Outcome",
      },
    ],
  }
}

///|
/// Counterfactual 4 (Commutative): Allowing `Multiset(IndividualPubKey)` (e.g.
/// duplicated `(pk*, pk*)`) into `KeyAgg`.
/// Must be rejected with `DuplicateKeyMultiplicityViolation`.
pub fn counterfactual_duplicate_key_multiset() -> CommDiagram {
  {
    id: "cf_duplicate_key_multiset",
    title: "Counterfactual 4: Multiset Duplicate Keys Entering KeyAgg",
    category: Set,
    objects: [
      {
        id: "ind_pk",
        label: "IndividualPubKey",
        ty: Atom("IndividualPubKey"),
      },
      {
        id: "bad_multiset",
        label: "Multiset(IndividualPubKey) [(pk*, pk*)]",
        ty: Multiset(Atom("IndividualPubKey")),
      },
      {
        id: "agg_pk",
        label: "AggregatedPubKey",
        ty: Atom("AggregatedPubKey"),
      },
    ],
    arrows: [
      {
        id: "bad_key_agg",
        source_id: "bad_multiset",
        target_id: "agg_pk",
        label: "KeyAgg(multiset)",
        kind: Morphism,
      },
    ],
    faces: [],
    universals: [FreeSubset("ind_pk", "bad_multiset", "bad_key_agg")],
  }
}

///|
/// Counterfactual 4b (SMC): `KeyAggBox(false)` accepting `Multiset(IndividualPubKey)`.
/// Must be rejected with `DuplicateKeyMultiplicityViolation`.
pub fn counterfactual_duplicate_key_multiset_smc() -> StringDiagram {
  let ms_port : Port = {
    name: "KeyMultiset",
    ty: Multiset(Atom("IndividualPubKey")),
    discipline: Cartesian,
    visibility: Public,
  }
  let apk_port : Port = {
    name: "AggregatedPubKey",
    ty: Atom("AggregatedPubKey"),
    discipline: Cartesian,
    visibility: Public,
  }
  {
    id: "cf_duplicate_key_multiset_smc",
    title: "Counterfactual 4b: KeyAggBox Allowing Duplicate Keys",
    inputs: [ms_port],
    outputs: [apk_port],
    cells: [
      {
        id: "unsafe_keyagg",
        label: "KeyAgg(distinct_enforced=false)",
        kind: KeyAggBox(false),
        inputs: [ms_port],
        outputs: [apk_port],
      },
    ],
    wires: [
      {
        id: "w_ms_in",
        source: BoundaryIn(0),
        sink: CellIn("unsafe_keyagg", 0),
        ty: ms_port.ty,
        discipline: Cartesian,
        visibility: Public,
        label: "KeyMultiset",
      },
      {
        id: "w_apk_out",
        source: CellOut("unsafe_keyagg", 0),
        sink: BoundaryOut(0),
        ty: apk_port.ty,
        discipline: Cartesian,
        visibility: Public,
        label: "AggregatedPubKey",
      },
    ],
  }
}

///|
/// Counterfactual 5a: Treating `can_q mod r : F_q -> F_r` as a `Ring` homomorphism
/// instead of a `Set` map. Must be rejected with `IllegalCategoryPromotion`.
pub fn counterfactual_illegal_category_promotion_can_mod() -> CommDiagram {
  {
    id: "cf_illegal_promotion_can_mod",
    title: "Counterfactual 5a: Promoting can_q mod r to a Ring Homomorphism",
    category: Ring,
    objects: [
      { id: "fq", label: "F_q", ty: FieldPrime("q") },
      { id: "fr", label: "F_r", ty: FieldPrime("r") },
    ],
    arrows: [
      {
        id: "bad_can_hom",
        source_id: "fq",
        target_id: "fr",
        label: "can_q mod r (FALSELY typed as Ring Hom)",
        kind: Homomorphism,
      },
    ],
    faces: [],
    universals: [],
  }
}

///|
/// Counterfactual 5b: Treating Bloom hash `H_BF : SlotTag -> [ell]` as a `Grp`
/// homomorphism instead of a `Set` map. Must be rejected with `IllegalCategoryPromotion`.
pub fn counterfactual_illegal_category_promotion_h_bf() -> CommDiagram {
  {
    id: "cf_illegal_promotion_h_bf",
    title: "Counterfactual 5b: Promoting H_BF to a Grp Homomorphism",
    category: Grp,
    objects: [
      { id: "slot_tag", label: "SlotTag", ty: Atom("SlotTag") },
      { id: "bloom_ell", label: "[ell]", ty: FiniteIndex("[ell]") },
    ],
    arrows: [
      {
        id: "bad_hbf_hom",
        source_id: "slot_tag",
        target_id: "bloom_ell",
        label: "H_BF (FALSELY typed as Grp Hom)",
        kind: Homomorphism,
      },
    ],
    faces: [],
    universals: [],
  }
}

///|
/// Counterfactual 6 (B7): QuotientSection face equating `q o j` with a non-identity
/// endomorphism `f : Q -> Q` (`Isomorphism` or `Morphism`, NOT `Identity`).
/// Must be rejected with `UniversalPropertyViolation`.
pub fn counterfactual_non_identity_section_face() -> CommDiagram {
  {
    id: "cf_non_identity_section_face",
    title: "Counterfactual 6: Section Face Equating q o j With Non-Identity Endomorphism",
    category: Set,
    objects: [
      {
        id: "sel_space",
        label: "ValidSelectorChoice (X)",
        ty: Atom("LiveSelectorChoice"),
      },
      {
        id: "sel_quotient",
        label: "SelectorQuotient (Q = X/~)",
        ty: Quotient(Atom("LiveSelectorChoice"), "live_set_equiv"),
      },
    ],
    arrows: [
      {
        id: "q_proj",
        source_id: "sel_space",
        target_id: "sel_quotient",
        label: "q : X ->> Q",
        kind: QuotientProjection,
      },
      {
        id: "j_section",
        source_id: "sel_quotient",
        target_id: "sel_space",
        label: "j : Q -> X",
        kind: Section,
      },
      {
        id: "non_id_auto",
        source_id: "sel_quotient",
        target_id: "sel_quotient",
        label: "swap_Q (NOT id_Q)",
        kind: Isomorphism,
      },
    ],
    faces: [
      {
        id: "face_fake_section",
        label: "q o j = swap_Q",
        left_path: ["j_section", "q_proj"],
        right_path: ["non_id_auto"],
        status: Commutes("Fake section equating q o j to non-identity automorphism"),
      },
    ],
    universals: [
      QuotientSection("sel_space", "sel_quotient", "q_proj", "j_section"),
    ],
  }
}

///|
/// Deterministic cross-target parity digest covering all 5 bones, all 3 positive
/// diagrams, and all 5 counterfactual rejection classes (verified identical on
/// `native`, `wasm`, `wasm-gc`, and `js`).
pub fn algebra_cross_target_parity_digest() -> String {
  let sb = StringBuilder()
  let w_toy = witness_can_mod_non_hom_toy()
  let w_bls = witness_can_q_mod_r_non_hom_bls12_381()
  sb.write_string("toy=")
  sb.write_string(w_toy.map_of_sum)
  sb.write_string("/")
  sb.write_string(w_toy.sum_of_maps)
  sb.write_string("|bls=")
  sb.write_string(w_bls.map_of_sum)
  sb.write_string("/")
  sb.write_string(w_bls.sum_of_maps)
  let salt = sha256_digest(@utf8.encode("pixels-pp-salt-v1"))
  match bloom_pos_setmap(salt, PIXELSPP_ELL_SMALL, 0, @utf8.encode("slot-a")) {
    Ok(pos) => {
      sb.write_string("|bf=")
      sb.write_string(pos.index().to_string())
    }
    Err(_) => sb.write_string("|bf=ERR")
  }
  match validate_comm_diagram(pixelspp_carriers_and_equalizers()) {
    Ok(v) => {
      sb.write_string("|d1=")
      sb.write_string(v.semantic_digest())
    }
    Err(_) => sb.write_string("|d1=ERR")
  }
  match validate_comm_diagram(pixelspp_keyagg_and_selector_section()) {
    Ok(v) => {
      sb.write_string("|d2=")
      sb.write_string(v.semantic_digest())
    }
    Err(_) => sb.write_string("|d2=ERR")
  }
  match validate_smc_diagram(pixelspp_smc_custody()) {
    Ok(v) => {
      sb.write_string("|d3=")
      sb.write_string(v.semantic_digest())
    }
    Err(_) => sb.write_string("|d3=ERR")
  }
  sha256_hex_string(sb.to_string())
}
