import Mathlib

/-!
# A lock of nine convex bodies

Nine explicit polytopes, cut out by one integer plane for each pair, such that each of the 255 splits
into two non-empty groups has a certificate. List `i` of the planes holds, for the other bodies `j` in increasing order, the half-space of body `i`
bounded by the common plane of the pair; list `i` and list `j` hold opposite half-spaces.
-/


set_option autoImplicit false

open Set Matrix

namespace GF96

/-! ## Bodies, contacts, certificates, locks -/

/-- Points and vectors of 3-space, in coordinates. `x ⬝ᵥ y` is the scalar product, `x ⨯₃ y` the
vector product. -/
abbrev V : Type := Fin 3 → ℝ

/-- A body: a compact convex set with non-empty interior. -/
structure IsBody (K : Set V) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  interior_nonempty : (interior K).Nonempty

/-- A configuration: bodies with pairwise disjoint interiors (touching is allowed). -/
structure IsConfiguration {ι : Type*} (B : ι → Set V) : Prop where
  body : ∀ i, IsBody (B i)
  disjoint : ∀ i j, i ≠ j → Disjoint (interior (B i)) (interior (B j))

/-- The open round disc of radius `r` about `p` in the plane through `p` with normal `N`. -/
def disc (N p : V) (r : ℝ) : Set V :=
  {x | N ⬝ᵥ x = N ⬝ᵥ p ∧ (x - p) ⬝ᵥ (x - p) < r ^ 2}

/-- The data of a contact: two bodies, a normal, a mark, a weight. -/
structure Contact (ι : Type*) where
  a : ι
  b : ι
  N : V
  p : V
  w : ℝ

/-- A contact that crosses the split `S`, `Sᶜ`: `a` is in `S`, `b` is not, the plane through the mark
`p` with normal `N` separates them, with `N` pointing out of `a`, and `p` is the centre of a disc of
this plane that lies in both bodies. The weight is positive. -/
structure Contact.Valid {ι : Type*} (B : ι → Set V) (S : Set ι) (c : Contact ι) : Prop where
  a_mem : c.a ∈ S
  b_notMem : c.b ∉ S
  normal_ne : c.N ≠ 0
  weight_pos : 0 < c.w
  a_side : ∀ x ∈ B c.a, c.N ⬝ᵥ x ≤ c.N ⬝ᵥ c.p
  b_side : ∀ x ∈ B c.b, c.N ⬝ᵥ c.p ≤ c.N ⬝ᵥ x
  disc_subset : ∃ r > 0, disc c.N c.p r ⊆ B c.a ∩ B c.b

/-- A force balance of the split `S`, `Sᶜ`: crossing contacts with zero total force whose normals
span 3-space. -/
def HasForceBalance {ι : Type*} (B : ι → Set V) (S : Set ι) : Prop :=
  ∃ L : List (Contact ι), (∀ c ∈ L, c.Valid B S) ∧ (L.map fun c => c.w • c.N).sum = 0 ∧
    Submodule.span ℝ {N : V | ∃ c ∈ L, c.N = N} = ⊤

/-- A certificate of the split `S`, `Sᶜ`: crossing contacts with zero total force and zero total
moment whose normals span 3-space. -/
def HasCertificate {ι : Type*} (B : ι → Set V) (S : Set ι) : Prop :=
  ∃ L : List (Contact ι), (∀ c ∈ L, c.Valid B S) ∧ (L.map fun c => c.w • c.N).sum = 0 ∧
    (L.map fun c => c.w • (c.p ⨯₃ c.N)).sum = 0 ∧
    Submodule.span ℝ {N : V | ∃ c ∈ L, c.N = N} = ⊤

/-- A lock: a configuration in which every split into two non-empty groups has a certificate. -/
def IsLock {ι : Type*} (B : ι → Set V) : Prop :=
  IsConfiguration B ∧ ∀ S : Set ι, S.Nonempty → Sᶜ.Nonempty → HasCertificate B S

/-! ## General lemmas -/

theorem dot3 (a b : V) : a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [dotProduct, Fin.sum_univ_three]

theorem continuous_dot (N : V) : Continuous fun x : V => N ⬝ᵥ x := by
  simp only [dot3]; fun_prop

theorem isOpen_lt_half (N : V) (h : ℝ) : IsOpen {x : V | N ⬝ᵥ x < h} :=
  isOpen_lt (continuous_dot N) continuous_const

theorem isClosed_half (N : V) (h : ℝ) : IsClosed {x : V | N ⬝ᵥ x ≤ h} :=
  isClosed_le (continuous_dot N) continuous_const

theorem convex_half (N : V) (h : ℝ) : Convex ℝ {x : V | N ⬝ᵥ x ≤ h} := by
  intro x hx y hy a b ha hb hab
  have h1 : N ⬝ᵥ x ≤ h := hx
  have h2 : N ⬝ᵥ y ≤ h := hy
  have h3 : a * h + b * h = h := by rw [← add_mul, hab, one_mul]
  change N ⬝ᵥ (a • x + b • y) ≤ h
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem dot_self_pos {N : V} (hN : N ≠ 0) : 0 < N ⬝ᵥ N := by
  rcases (dotProduct_self_star_nonneg N).lt_or_eq with h | h
  · simpa using h
  · exact absurd (dotProduct_self_eq_zero.1 (by simpa using h.symm)) hN

/-- An interior point of a set in a half-space is strictly inside the half-space. -/
theorem interior_lt {K : Set V} {N : V} {h : ℝ} (hN : N ≠ 0) (hK : ∀ x ∈ K, N ⬝ᵥ x ≤ h)
    {x : V} (hx : x ∈ interior K) : N ⬝ᵥ x < h := by
  have hc : Continuous fun t : ℝ => x + t • N := by fun_prop
  have hn : ∀ᶠ t : ℝ in nhds 0, x + t • N ∈ K := by
    have := hc.continuousAt (x := 0)
    refine this (by simpa using mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨e, he, h1⟩ := Metric.eventually_nhds_iff.1 hn
  have h2 := hK _ (h1 (y := e / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith))
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h2
  nlinarith [dot_self_pos hN, mul_pos (half_pos he) (dot_self_pos hN)]

theorem disjoint_interior {A B : Set V} {N : V} {h : ℝ} (hN : N ≠ 0) (hA : ∀ x ∈ A, N ⬝ᵥ x ≤ h)
    (hB : ∀ x ∈ B, h ≤ N ⬝ᵥ x) : Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have h3 := interior_lt hN hA h1
  have h4 := interior_lt (N := -N) (h := -h) (neg_ne_zero.2 hN)
    (fun y hy => by rw [neg_dotProduct]; linarith [hB y hy]) h2
  rw [neg_dotProduct] at h4; linarith

/-- Inside every open set about `p` there is a round disc about `p`. -/
theorem exists_disc_subset {U : Set V} (hU : IsOpen U) {p : V} (hp : p ∈ U) (N : V) :
    ∃ r > 0, disc N p r ⊆ U := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU p hp
  refine ⟨r, hr, fun x hx => h ?_⟩
  have h2 := hx.2
  rw [dot3] at h2
  simp only [Pi.sub_apply] at h2
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq]
  apply abs_lt_of_sq_lt_sq _ hr.le
  fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (x 0 - p 0), sq_nonneg (x 1 - p 1), sq_nonneg (x 2 - p 2)]

theorem disc_mono {N p : V} {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : disc N p r ⊆ disc N p s :=
  fun _ hx => ⟨hx.1, hx.2.trans_le (pow_le_pow_left₀ hr h 2)⟩

theorem disc_neg (N p : V) (r : ℝ) : disc (-N) p r = disc N p r := by
  ext x; simp [disc, neg_dotProduct]

/-- The same contact seen from the other group. -/
def Contact.flip {ι : Type*} (c : Contact ι) : Contact ι := ⟨c.b, c.a, -c.N, c.p, c.w⟩

theorem Contact.Valid.flip {ι : Type*} {B : ι → Set V} {S : Set ι} {c : Contact ι}
    (h : c.Valid B S) : c.flip.Valid B Sᶜ where
  a_mem := h.b_notMem
  b_notMem := fun h' => h' h.a_mem
  normal_ne := neg_ne_zero.2 h.normal_ne
  weight_pos := h.weight_pos
  a_side := fun x hx => by
    have := h.b_side x hx
    simp only [Contact.flip, neg_dotProduct]; linarith
  b_side := fun x hx => by
    have := h.a_side x hx
    simp only [Contact.flip, neg_dotProduct]; linarith
  disc_subset := by
    obtain ⟨r, hr, h1⟩ := h.disc_subset
    exact ⟨r, hr, by simpa only [Contact.flip, disc_neg, inter_comm] using h1⟩

theorem list_sum_neg {α : Type*} (L : List α) (f : α → V) :
    (L.map fun c => -f c).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih]; abel

/-- A certificate of `S` is one of the complement. -/
theorem HasCertificate.compl {ι : Type*} {B : ι → Set V} {S : Set ι} (h : HasCertificate B S) :
    HasCertificate B Sᶜ := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  refine ⟨L.map Contact.flip, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact (h1 d hd).flip
  · simp only [List.map_map, Function.comp_def, Contact.flip, smul_neg]
    rw [list_sum_neg, h2, neg_zero]
  · simp only [List.map_map, Function.comp_def, Contact.flip, map_neg, smul_neg]
    rw [list_sum_neg, h3, neg_zero]
  · rw [eq_top_iff, ← h4, Submodule.span_le]
    rintro N ⟨c, hc, rfl⟩
    have : -c.N ∈ Submodule.span ℝ {N : V | ∃ c ∈ L.map Contact.flip, c.N = N} :=
      Submodule.subset_span ⟨c.flip, List.mem_map_of_mem hc, rfl⟩
    simpa using Submodule.neg_mem _ this

/-! ## Polytopes with integer data, and the integer check -/

/-- The half-space `a x + b y + c z ≤ h` with integer entries. -/
structure HS where
  a : ℤ
  b : ℤ
  c : ℤ
  h : ℤ

/-- The outward normal of a half-space. -/
def HS.vec (q : HS) : V := ![(q.a : ℝ), (q.b : ℝ), (q.c : ℝ)]

/-- The intersection of finitely many half-spaces. -/
def poly (L : List HS) : Set V := {x | ∀ q ∈ L, q.vec ⬝ᵥ x ≤ (q.h : ℝ)}

/-- The bodies given by a list of lists of half-spaces. -/
def bodies (P : List (List HS)) (n : ℕ) : Fin n → Set V := fun i => poly (P.getD i [])

/-- One line of a certificate: the body `i` in the group, the body `j` outside it, the number `k` of
the half-space of `i` whose plane is used, the weight `w`, and `w` times the mark, `(x, y, z)`. -/
structure Row where
  i : ℕ
  j : ℕ
  k : ℕ
  w : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

def HS.eqb (q r : HS) : Bool :=
  decide (q.a = r.a) && decide (q.b = r.b) && decide (q.c = r.c) && decide (q.h = r.h)

def HS.neg (q : HS) : HS := ⟨-q.a, -q.b, -q.c, -q.h⟩

def HS.nonzero (q : HS) : Bool := !(decide (q.a = 0) && decide (q.b = 0) && decide (q.c = 0))

/-- `(x, y, z) / w` is strictly inside the half-space. -/
def HS.strict (q : HS) (w x y z : ℤ) : Bool := decide (q.a * x + q.b * y + q.c * z < q.h * w)

def Row.plane (P : List (List HS)) (r : Row) : HS := (P.getD r.i []).getD r.k ⟨0, 0, 0, 0⟩

def Row.check (P : List (List HS)) (n m : ℕ) (r : Row) : Bool :=
  let A := P.getD r.i []
  let B := P.getD r.j []
  let q := r.plane P
  decide (r.i < n) && decide (r.j < n) && m.testBit r.i && !m.testBit r.j && decide (r.k < A.length) &&
  q.nonzero && B.any (fun s => s.eqb q.neg) && decide (0 < r.w) &&
  decide (q.a * r.x + q.b * r.y + q.c * r.z = q.h * r.w) &&
  A.all (fun s => s.eqb q || s.strict r.w r.x r.y r.z) &&
  B.all (fun s => s.eqb q.neg || s.strict r.w r.x r.y r.z)

/-- The sum of an integer expression over the rows is 0. -/
def sumZero (P : List (List HS)) (R : List Row) (f : HS → Row → ℤ) : Bool :=
  decide ((R.map fun r => f (r.plane P) r).sum = 0)

def det3 (p q r : HS) : ℤ :=
  p.a * (q.b * r.c - q.c * r.b) - p.b * (q.a * r.c - q.c * r.a) + p.c * (q.a * r.b - q.b * r.a)

def spanCheck (Q : List HS) : Bool :=
  Q.any fun p => Q.any fun q => Q.any fun r => !decide (det3 p q r = 0)

/-- The rows `R` are a certificate of the group of the bodies `i` with bit `i` of `m` set. -/
def splitCheck (P : List (List HS)) (n m : ℕ) (R : List Row) : Bool :=
  R.all (fun r => r.check P n m) &&
  sumZero P R (fun q r => r.w * q.a) && sumZero P R (fun q r => r.w * q.b) &&
  sumZero P R (fun q r => r.w * q.c) &&
  sumZero P R (fun q r => r.y * q.c - r.z * q.b) && sumZero P R (fun q r => r.z * q.a - r.x * q.c) &&
  sumZero P R (fun q r => r.x * q.b - r.y * q.a) &&
  spanCheck (R.map fun r => r.plane P)

def splitsCheck (P : List (List HS)) (n : ℕ) : ℕ → List (List Row) → Bool
  | _, [] => true
  | m, R :: C => splitCheck P n m R && splitsCheck P n (m + 1) C

/-- `(x, y, z) / w` is an interior point of the polytope. -/
def innerCheck (L : List HS) (t : ℤ × ℤ × ℤ × ℤ) : Bool :=
  decide (0 < t.1) && L.all fun q => q.nonzero && q.strict t.1 t.2.1 t.2.2.1 t.2.2.2

/-- The bodies `i` and `j` have a common plane, with the bodies on different sides. -/
def pairCheck (P : List (List HS)) (i j : ℕ) : Bool :=
  decide (i = j) || (P.getD i []).any fun q => q.nonzero && (P.getD j []).any fun s => s.eqb q.neg

/-- The integer check of `n + 1` bodies: an interior point of each body and a separating plane for each
pair. -/
def bodiesCheck (n : ℕ) (P : List (List HS)) (I : List (ℤ × ℤ × ℤ × ℤ)) : Bool :=
  decide (0 < n) && (List.range (n + 1)).all (fun i => innerCheck (P.getD i []) (I.getD i (0, 0, 0, 0))) &&
  (List.range (n + 1)).all (fun i => (List.range (n + 1)).all fun j => pairCheck P i j)

theorem HS.eqb_iff {q r : HS} : q.eqb r = true ↔ q = r := by
  cases q; cases r; simp [HS.eqb, and_assoc]

theorem HS.vec_neg (q : HS) : q.neg.vec = -q.vec := by
  ext i; fin_cases i <;> simp [HS.vec, HS.neg]

theorem HS.vec_ne {q : HS} (h : q.nonzero = true) : q.vec ≠ 0 := by
  intro h0
  have h1 := congrFun h0 0
  have h2 := congrFun h0 1
  have h3 := congrFun h0 2
  simp [HS.vec] at h1 h2 h3
  simp [HS.nonzero, h1, h2, h3] at h

/-- The point `(x, y, z) / w`. -/
noncomputable def ptOf (w x y z : ℤ) : V := ![(x : ℝ) / w, (y : ℝ) / w, (z : ℝ) / w]

theorem dot_ptOf (q : HS) {w : ℤ} (hw : 0 < w) (x y z : ℤ) :
    q.vec ⬝ᵥ ptOf w x y z * w = ((q.a * x + q.b * y + q.c * z : ℤ) : ℝ) := by
  have : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [dot3]; simp [HS.vec, ptOf]; field_simp

theorem dot_ptOf_eq (q : HS) {w x y z : ℤ} (hw : 0 < w)
    (h : q.a * x + q.b * y + q.c * z = q.h * w) : q.vec ⬝ᵥ ptOf w x y z = q.h := by
  have h1 := dot_ptOf q hw x y z
  have h2 : (0 : ℝ) < w := by exact_mod_cast hw
  rw [h] at h1; push_cast at h1
  exact mul_right_cancel₀ h2.ne' h1

theorem dot_ptOf_lt (q : HS) {w x y z : ℤ} (hw : 0 < w)
    (h : q.strict w x y z = true) : q.vec ⬝ᵥ ptOf w x y z < q.h := by
  have h1 := dot_ptOf q hw x y z
  have h2 : (0 : ℝ) < w := by exact_mod_cast hw
  have h3 : ((q.a * x + q.b * y + q.c * z : ℤ) : ℝ) < ((q.h * w : ℤ) : ℝ) := by
    exact_mod_cast of_decide_eq_true h
  rw [← h1] at h3; push_cast at h3
  exact lt_of_mul_lt_mul_right h3 h2.le

theorem isClosed_poly (L : List HS) : IsClosed (poly L) := by
  have : poly L = ⋂ q ∈ L, {x : V | q.vec ⬝ᵥ x ≤ (q.h : ℝ)} := by ext x; simp [poly]
  rw [this]
  exact isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_half _ _

theorem convex_poly (L : List HS) : Convex ℝ (poly L) := by
  have : poly L = ⋂ q ∈ L, {x : V | q.vec ⬝ᵥ x ≤ (q.h : ℝ)} := by ext x; simp [poly]
  rw [this]
  exact convex_iInter₂ fun q _ => convex_half _ _

theorem isOpen_strict (L : List HS) : IsOpen {x : V | ∀ q ∈ L, q.vec ⬝ᵥ x < (q.h : ℝ)} := by
  induction L with
  | nil => simp
  | cons q l ih =>
    have : {x : V | ∀ s ∈ q :: l, s.vec ⬝ᵥ x < (s.h : ℝ)} =
        {x : V | q.vec ⬝ᵥ x < (q.h : ℝ)} ∩ {x : V | ∀ s ∈ l, s.vec ⬝ᵥ x < (s.h : ℝ)} := by
      ext x; simp
    rw [this]; exact (isOpen_lt_half _ _).inter ih

theorem mem_interior_poly {L : List HS} {x : V} (h : ∀ q ∈ L, q.vec ⬝ᵥ x < (q.h : ℝ)) :
    x ∈ interior (poly L) :=
  by
  refine interior_maximal ?_ (isOpen_strict L) h
  intro y hy q hq
  exact (hy q hq).le

/-- A point of the plane of `q` that is strictly inside the other half-spaces of both polytopes is the
centre of a disc in both. -/
theorem disc_of_strict {A B : List HS} {q : HS} {p : V} (hp : q.vec ⬝ᵥ p = q.h)
    (hA : ∀ s ∈ A, s = q ∨ s.vec ⬝ᵥ p < (s.h : ℝ))
    (hB : ∀ s ∈ B, s = q.neg ∨ s.vec ⬝ᵥ p < (s.h : ℝ)) :
    ∃ r > 0, disc q.vec p r ⊆ poly A ∩ poly B := by
  classical
  let O : List HS := (A.filter fun s => !s.eqb q) ++ (B.filter fun s => !s.eqb q.neg)
  obtain ⟨r, hr, h⟩ := exists_disc_subset (isOpen_strict O) (p := p) (by
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hs
      rcases hA s h1 with h3 | h3
      · rw [HS.eqb_iff.2 h3] at h2; simp at h2
      · exact h3
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hs
      rcases hB s h1 with h3 | h3
      · rw [HS.eqb_iff.2 h3] at h2; simp at h2
      · exact h3) q.vec
  refine ⟨r, hr, fun x hx => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · by_cases h3 : s = q
    · rw [h3, hx.1, hp]
    · refine (h hx s (List.mem_append.2 (Or.inl (List.mem_filter.2 ⟨hs, ?_⟩)))).le
      simpa [← HS.eqb_iff] using h3
  · by_cases h3 : s = q.neg
    · rw [h3, HS.vec_neg, neg_dotProduct, hx.1, hp]; simp [HS.neg]
    · refine (h hx s (List.mem_append.2 (Or.inr (List.mem_filter.2 ⟨hs, ?_⟩)))).le
      simpa [← HS.eqb_iff] using h3

/-- The geometric contact of a row. -/
noncomputable def Row.toContact (P : List (List HS)) (n : ℕ) (r : Row) : Contact (Fin (n + 1)) :=
  ⟨Fin.ofNat (n + 1) r.i, Fin.ofNat (n + 1) r.j, (r.plane P).vec, ptOf r.w r.x r.y r.z, r.w⟩

theorem Row.valid_of_check {P : List (List HS)} {n m : ℕ} {r : Row}
    (h : r.check P (n + 1) m = true) :
    0 < r.w ∧ (r.toContact P n).Valid (bodies P (n + 1)) {i | m.testBit i = true} := by
  simp only [Row.check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_true,
    List.all_eq_true, Bool.or_eq_true, HS.eqb_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hbi⟩, hbj⟩, hk⟩, hq⟩, ⟨s, hs, rfl⟩⟩, hw⟩, hp⟩, hA⟩, hB⟩ := h
  have hi' : (r.i % (n + 1)) = r.i := Nat.mod_eq_of_lt hi
  have hj' : (r.j % (n + 1)) = r.j := Nat.mod_eq_of_lt hj
  have hqA : r.plane P ∈ P.getD r.i [] := by
    unfold Row.plane
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have hpl := dot_ptOf_eq (r.plane P) hw hp
  refine ⟨hw, ?_, ?_, HS.vec_ne hq, ?_, ?_, ?_, ?_⟩
  · simpa [Row.toContact, Fin.ofNat, hi'] using hbi
  · simpa [Row.toContact, Fin.ofNat, hj'] using hbj
  · simpa [Row.toContact] using hw
  · intro x hx
    simp only [Row.toContact, bodies, Fin.ofNat, hi'] at hx ⊢
    rw [hpl]; exact hx _ hqA
  · intro x hx
    simp only [Row.toContact, bodies, Fin.ofNat, hj'] at hx ⊢
    have := hx _ hs
    rw [HS.vec_neg, neg_dotProduct] at this
    rw [hpl]; simp only [HS.neg, Int.cast_neg] at this; linarith
  · simp only [Row.toContact, bodies, Fin.ofNat, hi', hj']
    exact disc_of_strict hpl (fun s hs => (hA s hs).imp id (dot_ptOf_lt s hw))
      (fun s hs => (hB s hs).imp id (dot_ptOf_lt s hw))

theorem vecsum_zero {α : Type*} (L : List α) (f : α → V) (g : Fin 3 → α → ℤ)
    (hf : ∀ c ∈ L, ∀ i, f c i = (g i c : ℝ)) (h : ∀ i, (L.map (g i)).sum = 0) :
    (L.map f).sum = 0 := by
  have key : ∀ M : List α, (∀ c ∈ M, ∀ i, f c i = (g i c : ℝ)) → ∀ i,
      (M.map f).sum i = (((M.map (g i)).sum : ℤ) : ℝ) := by
    intro M
    induction M with
    | nil => intro _ i; simp
    | cons a l ih =>
      intro hM i
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, Int.cast_add]
      rw [ih (fun c hc => hM c (List.mem_cons_of_mem _ hc)) i, hM a (List.mem_cons_self ..) i]
  ext i
  rw [key L hf i, h i]; simp

theorem span_of_det {T : Set V} {p q r : HS} (hp : p.vec ∈ T) (hq : q.vec ∈ T) (hr : r.vec ∈ T)
    (h : det3 p q r ≠ 0) : Submodule.span ℝ T = ⊤ := by
  have hd : ((det3 p q r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h
  rw [eq_top_iff]
  intro v _
  have hp' := Submodule.subset_span (R := ℝ) hp
  have hq' := Submodule.subset_span (R := ℝ) hq
  have hr' := Submodule.subset_span (R := ℝ) hr
  let D : ℝ := ((det3 p q r : ℤ) : ℝ)
  have : v = ((v ⬝ᵥ (q.vec ⨯₃ r.vec)) / D) • p.vec + ((v ⬝ᵥ (r.vec ⨯₃ p.vec)) / D) • q.vec +
      ((v ⬝ᵥ (p.vec ⨯₃ q.vec)) / D) • r.vec := by
    have hD : D ≠ 0 := hd
    have hD' : D = (p.a * (q.b * r.c - q.c * r.b) - p.b * (q.a * r.c - q.c * r.a) +
      p.c * (q.a * r.b - q.b * r.a) : ℝ) := by simp only [D, det3]; push_cast; ring
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
      eq_div_iff hD, hD']
    simp only [dot3]
    fin_cases i <;> simp [cross_apply, HS.vec] <;> ring
  rw [this]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hp')
    (Submodule.smul_mem _ _ hq')) (Submodule.smul_mem _ _ hr')

theorem hasCertificate_of_splitCheck {P : List (List HS)} {n m : ℕ} {R : List Row}
    (h : splitCheck P (n + 1) m R = true) :
    HasCertificate (bodies P (n + 1)) {i | m.testBit i = true} := by
  simp only [splitCheck, Bool.and_eq_true, List.all_eq_true, sumZero, decide_eq_true_eq, spanCheck,
    List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, p, ⟨rp, hrp, rfl⟩, q, ⟨rq, hrq, rfl⟩, r,
    ⟨rr, hrr, rfl⟩, h8⟩ := h
  refine ⟨R.map (Row.toContact P n), ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    exact (Row.valid_of_check (h1 r hr)).2
  · rw [List.map_map]
    refine vecsum_zero R _ ![fun r => r.w * (r.plane P).a, fun r => r.w * (r.plane P).b,
      fun r => r.w * (r.plane P).c] ?_ ?_
    · intro r _ i
      fin_cases i <;> simp [Row.toContact, HS.vec]
    · intro i; fin_cases i <;> assumption
  · rw [List.map_map]
    refine vecsum_zero R _ ![fun r => r.y * (r.plane P).c - r.z * (r.plane P).b,
      fun r => r.z * (r.plane P).a - r.x * (r.plane P).c,
      fun r => r.x * (r.plane P).b - r.y * (r.plane P).a] ?_ ?_
    · intro r hr i
      have hw : (r.w : ℝ) ≠ 0 := by exact_mod_cast (Row.valid_of_check (h1 r hr)).1.ne'
      fin_cases i <;> simp [Row.toContact, HS.vec, ptOf, cross_apply] <;> field_simp
    · intro i; fin_cases i <;> assumption
  · have hm : ∀ r ∈ R, (r.plane P).vec ∈
        {N : V | ∃ c ∈ R.map (Row.toContact P n), c.N = N} :=
      fun r hr => ⟨r.toContact P n, List.mem_map_of_mem hr, rfl⟩
    exact span_of_det (hm rp hrp) (hm rq hrq) (hm rr hrr) h8

theorem splitsCheck_get {P : List (List HS)} {n : ℕ} : ∀ (C : List (List Row)) (m : ℕ),
    splitsCheck P n m C = true → ∀ k, k < C.length → ∃ R, splitCheck P n (m + k) R = true
  | [], _, _, k, hk => by simp at hk
  | R :: C, m, h, k, hk => by
    simp only [splitsCheck, Bool.and_eq_true] at h
    cases k with
    | zero => exact ⟨R, h.1⟩
    | succ k =>
      obtain ⟨R', h'⟩ := splitsCheck_get C (m + 1) h.2 k (by simpa using hk)
      exact ⟨R', by rwa [show m + (k + 1) = m + 1 + k by ring]⟩

/-- Blocks of certificates can be checked one by one. -/
theorem splitsCheck_append {P : List (List HS)} {n k : ℕ} {D : List (List Row)}
    (h' : splitsCheck P n k D = true) : ∀ (C : List (List Row)) (m : ℕ), splitsCheck P n m C = true →
      m + C.length = k → splitsCheck P n m (C ++ D) = true
  | [], m, _, hk => by
    have : m = k := by simpa using hk
    rw [this, List.nil_append]; exact h'
  | R :: C, m, h, hk => by
    simp only [splitsCheck, Bool.and_eq_true, List.cons_append] at h ⊢
    exact ⟨h.1, splitsCheck_append h' C (m + 1) h.2 (by rw [List.length_cons] at hk; omega)⟩

/-- A closed set that has a certificate as a single body is bounded, hence compact: no point can go
far against normals that span and have a positive relation. -/
theorem isCompact_of_certificate {ι : Type*} {B : ι → Set V} {i : ι} (hc : IsClosed (B i))
    (h : HasCertificate B {i}) : IsCompact (B i) := by
  obtain ⟨L, h1, h2, -, h4⟩ := h
  have hai : ∀ c ∈ L, c.a = i := fun c hc => (h1 c hc).a_mem
  have hsum : ∀ (M : List (Contact ι)) (x : V), (M.map fun c => c.w * (c.N ⬝ᵥ c.p - c.N ⬝ᵥ x)).sum =
      (M.map fun c => c.w * (c.N ⬝ᵥ c.p)).sum - (M.map fun c => c.w • c.N).sum ⬝ᵥ x := by
    intro M x
    induction M with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have key : ∀ u : V, ∃ C : ℝ, ∀ x ∈ B i, |u ⬝ᵥ x| ≤ C := by
    intro u
    have hu : u ∈ Submodule.span ℝ {N : V | ∃ c ∈ L, c.N = N} := h4 ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem N hN =>
      obtain ⟨c, hcL, rfl⟩ := hN
      have hw := (h1 c hcL).weight_pos
      set K := (L.map fun c => c.w * (c.N ⬝ᵥ c.p)).sum with hK
      refine ⟨|c.N ⬝ᵥ c.p| + K / c.w, fun x hx => ?_⟩
      have h5 : c.N ⬝ᵥ x ≤ c.N ⬝ᵥ c.p := (h1 c hcL).a_side x (hai c hcL ▸ hx)
      have h6 : c.w * (c.N ⬝ᵥ c.p - c.N ⬝ᵥ x) ≤ K := by
        have h7 := hsum L x
        rw [h2, zero_dotProduct, sub_zero, ← hK] at h7
        rw [← h7]
        refine List.single_le_sum ?_ _ (List.mem_map_of_mem hcL)
        intro y hy
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
        exact mul_nonneg (h1 d hd).weight_pos.le
          (sub_nonneg.2 ((h1 d hd).a_side x (hai d hd ▸ hx)))
      have h8 : c.N ⬝ᵥ c.p - c.N ⬝ᵥ x ≤ K / c.w := by rw [le_div_iff₀ hw]; linarith
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (c.N ⬝ᵥ c.p)]
      · linarith [le_abs_self (c.N ⬝ᵥ c.p), sub_nonneg.2 h5]
    | zero => exact ⟨0, fun x _ => by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨C, hC⟩ := hu
      obtain ⟨D, hD⟩ := hv
      refine ⟨C + D, fun x hx => ?_⟩
      rw [add_dotProduct]
      exact (abs_add_le _ _).trans (add_le_add (hC x hx) (hD x hx))
    | smul t u _ hu =>
      obtain ⟨C, hC⟩ := hu
      refine ⟨|t| * C, fun x hx => ?_⟩
      rw [smul_dotProduct, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg t)
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  rw [isBounded_iff_forall_norm_le]
  obtain ⟨C0, h0⟩ := key ![1, 0, 0]
  obtain ⟨C1, h1'⟩ := key ![0, 1, 0]
  obtain ⟨C2, h2'⟩ := key ![0, 0, 1]
  refine ⟨max (max |C0| |C1|) |C2|, fun x hx => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have a0 := (h0 x hx).trans (le_abs_self C0)
  have a1 := (h1' x hx).trans (le_abs_self C1)
  have a2 := (h2' x hx).trans (le_abs_self C2)
  simp only [dot3] at a0 a1 a2
  simp at a0 a1 a2
  fin_cases j
  · simp [a0]
  · simp [a1]
  · simp [a2]

theorem interior_of_innerCheck {L : List HS} {t : ℤ × ℤ × ℤ × ℤ} (h : innerCheck L t = true) :
    ptOf t.1 t.2.1 t.2.2.1 t.2.2.2 ∈ interior (poly L) := by
  simp only [innerCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact mem_interior_poly fun q hq => dot_ptOf_lt q h.1 (h.2 q hq).2

theorem disjoint_of_pairCheck {P : List (List HS)} {n : ℕ} {i j : Fin n} (h : pairCheck P i j = true)
    (hij : i ≠ j) : Disjoint (interior (bodies P n i)) (interior (bodies P n j)) := by
  simp only [pairCheck, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    HS.eqb_iff] at h
  rcases h with h | ⟨q, hq, hq0, s, hs, rfl⟩
  · exact absurd (Fin.ext h) hij
  · refine disjoint_interior (HS.vec_ne hq0) (fun x hx => hx q hq) (fun x hx => ?_)
    have := hx _ hs
    rw [HS.vec_neg, neg_dotProduct] at this
    simp only [HS.neg, Int.cast_neg] at this; linarith

/-- The bridge: the integer checks of the bodies and of the certificates of the masks `1, ..., 2 ^ n - 1`
imply that the polytopes form a lock. -/
theorem isLock_of_checks {n : ℕ} {P : List (List HS)} {I : List (ℤ × ℤ × ℤ × ℤ)}
    {C : List (List Row)} (h : bodiesCheck n P I = true) (hC : C.length = 2 ^ n - 1)
    (hS : splitsCheck P (n + 1) 1 C = true) : IsLock (bodies P (n + 1)) := by
  simp only [bodiesCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hI⟩, hP⟩ := h
  -- certificates for the groups without the last body
  have h1 : ∀ S : Set (Fin (n + 1)), S.Nonempty → Fin.last n ∉ S →
      HasCertificate (bodies P (n + 1)) S := by
    classical
    intro S hne hl
    let m := Nat.ofBits fun i : Fin (n + 1) => decide (i ∈ S)
    have hbit : ∀ i : Fin (n + 1), m.testBit i = true ↔ i ∈ S := by
      intro i
      rw [Nat.testBit_ofBits_lt _ _ i.2]; simp
    have hm : m < 2 ^ n := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rcases Nat.lt_or_ge i (n + 1) with h2 | h2
      · have h3 : i = n := by omega
        subst h3
        have := (hbit (Fin.last i)).not.2 hl
        simpa using this
      · exact Nat.testBit_ofBits_ge _ _ h2
    have hm0 : 0 < m := by
      obtain ⟨i, hi⟩ := hne
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · have := (hbit i).2 hi
        rw [h0] at this; simp at this
      · exact h0
    obtain ⟨R, hR⟩ := splitsCheck_get C 1 hS (m - 1) (by omega)
    rw [show 1 + (m - 1) = m by omega] at hR
    have h2 := hasCertificate_of_splitCheck hR
    have h3 : {i : Fin (n + 1) | m.testBit i = true} = S := by ext i; exact hbit i
    rwa [h3] at h2
  have h2 : ∀ S : Set (Fin (n + 1)), S.Nonempty → Sᶜ.Nonempty →
      HasCertificate (bodies P (n + 1)) S := by
    intro S hS1 hS2
    by_cases hl : Fin.last n ∈ S
    · simpa using (h1 Sᶜ hS2 (by simpa using hl)).compl
    · exact h1 S hS1 hl
  have hint : ∀ i : Fin (n + 1), (interior (bodies P (n + 1) i)).Nonempty :=
    fun i => ⟨_, interior_of_innerCheck (hI i i.2)⟩
  refine ⟨⟨fun i => ⟨convex_poly _, ?_, hint i⟩, fun i j hij => ?_⟩, h2⟩
  · refine isCompact_of_certificate (isClosed_poly _) ?_
    refine h2 _ (singleton_nonempty i) ?_
    have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, by simpa using hj⟩
  · exact disjoint_of_pairCheck (hP i i.2 j j.2) hij

/-! ## The nine bodies -/

/-- The half-spaces `(a, b, c, h)`, for `a x + b y + c z ≤ h`, of the nine bodies. -/
def planes9 : List (List HS) :=
  [[⟨19, 13, 12, -1⟩, ⟨-13, -12, -19, 1⟩, ⟨12, 8, 22, 5⟩, ⟨22, 10, 10, 4⟩, ⟨23, 13, -2, 0⟩, ⟨19, 15, 10, -1⟩, ⟨-4, 10, -24, -2⟩, ⟨21, 14, -5, -4⟩],
   [⟨-19, -13, -12, 1⟩, ⟨12, 19, 13, -1⟩, ⟨-2, 23, 13, 0⟩, ⟨22, 12, 8, 5⟩, ⟨10, 22, 10, 4⟩, ⟨-5, 21, 14, -4⟩, ⟨10, 19, 15, -1⟩, ⟨-24, -4, 10, -2⟩],
   [⟨13, 12, 19, -1⟩, ⟨-12, -19, -13, 1⟩, ⟨10, 10, 22, 4⟩, ⟨13, -2, 23, 0⟩, ⟨8, 22, 12, 5⟩, ⟨10, -24, -4, -2⟩, ⟨14, -5, 21, -4⟩, ⟨15, 10, 19, -1⟩],
   [⟨-12, -8, -22, -5⟩, ⟨2, -23, -13, 0⟩, ⟨-10, -10, -22, -4⟩, ⟨12, 1, 23, 7⟩, ⟨-1, -23, -12, -7⟩, ⟨1, -24, -10, -6⟩, ⟨-13, 2, -23, -1⟩, ⟨15, -17, 12, 0⟩],
   [⟨-22, -10, -10, -4⟩, ⟨-22, -12, -8, -5⟩, ⟨-13, 2, -23, 0⟩, ⟨-12, -1, -23, -7⟩, ⟨23, 12, 1, 7⟩, ⟨12, 15, -17, 0⟩, ⟨-10, 1, -24, -6⟩, ⟨-23, -13, 2, -1⟩],
   [⟨-23, -13, 2, 0⟩, ⟨-10, -22, -10, -4⟩, ⟨-8, -22, -12, -5⟩, ⟨1, 23, 12, 7⟩, ⟨-23, -12, -1, -7⟩, ⟨2, -23, -13, -1⟩, ⟨-17, 12, 15, 0⟩, ⟨-24, -10, 1, -6⟩],
   [⟨-19, -15, -10, 1⟩, ⟨5, -21, -14, 4⟩, ⟨-10, 24, 4, 2⟩, ⟨-1, 24, 10, 6⟩, ⟨-12, -15, 17, 0⟩, ⟨-2, 23, 13, 1⟩, ⟨-6, 21, 15, 0⟩, ⟨-21, -15, 6, 0⟩],
   [⟨4, -10, 24, 2⟩, ⟨-10, -19, -15, 1⟩, ⟨-14, 5, -21, 4⟩, ⟨13, -2, 23, 1⟩, ⟨10, -1, 24, 6⟩, ⟨17, -12, -15, 0⟩, ⟨6, -21, -15, 0⟩, ⟨15, -6, 21, 0⟩],
   [⟨-21, -14, 5, 4⟩, ⟨24, 4, -10, 2⟩, ⟨-15, -10, -19, 1⟩, ⟨-15, 17, -12, 0⟩, ⟨23, 13, -2, 1⟩, ⟨24, 10, -1, 6⟩, ⟨21, 15, -6, 0⟩, ⟨-15, 6, -21, 0⟩]]

/-- An interior point of each body: `(w, x, y, z)` for `(x, y, z) / w`. -/
def inner9 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(5, -19, 8, 8), (5, 8, -19, 8), (5, 8, 8, -19), (3, 3, 3, -1), (3, -1, 3, 3), (3, 3, -1, 3), (2, 1, 0, 0), (2, 0, 1, 0), (2, 0, 0, 1)]

def cert9_1 : List Row :=
  [⟨0, 1, 0, 4281886177296, 1768391843064, -4191773913768, 1384310806956⟩,
   ⟨0, 2, 1, 640667303273256, -390590752020121, 109610692963800, 164299166180143⟩,
   ⟨0, 3, 2, 735765169438152, -379454091064437, 212192199822887, 297033515517314⟩,
   ⟨0, 7, 6, 168483977540928, -89394472739208, 64556114859516, 55837791443077⟩,
   ⟨0, 8, 7, 4384427718552, -429032033004, -428810081616, 504939407700⟩]
def cert9_2 : List Row :=
  [⟨1, 0, 0, 640667303273256, 164299166180143, -390590752020121, 109610692963800⟩,
   ⟨1, 2, 1, 4281886177296, 1384310806956, 1768391843064, -4191773913768⟩,
   ⟨1, 4, 3, 735765169438152, 297033515517314, -379454091064437, 212192199822887⟩,
   ⟨1, 6, 5, 4384427718552, 504939407700, -429032033004, -428810081616⟩,
   ⟨1, 8, 7, 168483977540928, 55837791443077, -89394472739208, 64556114859516⟩]
def cert9_3 : List Row :=
  [⟨0, 2, 1, 9715357930554738, -5971448129963007, 1676414514463920, 2515604925547227⟩,
   ⟨0, 3, 2, 8039339666659686, -5502970040965687, 1842170156462433, 4158862616963055⟩,
   ⟨0, 7, 6, 164727589104540, -72708460804980, 29276721159840, 38044009709475⟩,
   ⟨0, 8, 7, 2784084777802482, -388817438414768, -60532843278600, 424742619719880⟩,
   ⟨1, 2, 1, 384302997803340, 124218918317340, 158720337357120, -376201263645900⟩,
   ⟨1, 4, 3, 133885760209740, 65471929920810, -79452233839440, 22809143608020⟩,
   ⟨1, 6, 5, 396616713071040, 45641303506260, -47002552670700, -26514766333440⟩,
   ⟨1, 8, 7, 1398055500543240, 584439231387165, -996398219914020, 724483767254940⟩]
def cert9_4 : List Row :=
  [⟨2, 0, 0, 4281886177296, -4191773913768, 1384310806956, 1768391843064⟩,
   ⟨2, 1, 1, 640667303273256, 109610692963800, 164299166180143, -390590752020121⟩,
   ⟨2, 5, 4, 735765169438152, 212192199822887, 297033515517314, -379454091064437⟩,
   ⟨2, 6, 5, 168483977540928, 64556114859516, 55837791443077, -89394472739208⟩,
   ⟨2, 7, 6, 4384427718552, -428810081616, 504939407700, -429032033004⟩]
def cert9_5 : List Row :=
  [⟨0, 1, 0, 384302997803340, 158720337357120, -376201263645900, 124218918317340⟩,
   ⟨0, 3, 2, 133885760209740, -79452233839440, 22809143608020, 65471929920810⟩,
   ⟨0, 7, 6, 1398055500543240, -996398219914020, 724483767254940, 584439231387165⟩,
   ⟨0, 8, 7, 396616713071040, -47002552670700, -26514766333440, 45641303506260⟩,
   ⟨2, 1, 1, 9715357930554738, 1676414514463920, 2515604925547227, -5971448129963007⟩,
   ⟨2, 5, 4, 8039339666659686, 1842170156462433, 4158862616963055, -5502970040965687⟩,
   ⟨2, 6, 5, 164727589104540, 29276721159840, 38044009709475, -72708460804980⟩,
   ⟨2, 7, 6, 2784084777802482, -60532843278600, 424742619719880, -388817438414768⟩]
def cert9_6 : List Row :=
  [⟨1, 0, 0, 9715357930554738, 2515604925547227, -5971448129963007, 1676414514463920⟩,
   ⟨2, 0, 0, 384302997803340, -376201263645900, 124218918317340, 158720337357120⟩,
   ⟨1, 4, 3, 8039339666659686, 4158862616963055, -5502970040965687, 1842170156462433⟩,
   ⟨1, 6, 5, 2784084777802482, 424742619719880, -388817438414768, -60532843278600⟩,
   ⟨1, 8, 7, 164727589104540, 38044009709475, -72708460804980, 29276721159840⟩,
   ⟨2, 5, 4, 133885760209740, 22809143608020, 65471929920810, -79452233839440⟩,
   ⟨2, 6, 5, 1398055500543240, 724483767254940, 584439231387165, -996398219914020⟩,
   ⟨2, 7, 6, 396616713071040, -26514766333440, 45641303506260, -47002552670700⟩]
def cert9_7 : List Row :=
  [⟨0, 3, 2, 898353540, -1669278967, 172247040, 1052051772⟩,
   ⟨0, 7, 6, 4897079040, -819990108, -143157924, 485105803⟩,
   ⟨0, 8, 7, 1680552468, -164373744, -164374812, 193822776⟩,
   ⟨1, 4, 3, 898353540, 1052051772, -1669278967, 172247040⟩,
   ⟨1, 6, 5, 1680552468, 193822776, -164373744, -164374812⟩,
   ⟨1, 8, 7, 4897079040, 485105803, -819990108, -143157924⟩,
   ⟨2, 5, 4, 898353540, 172247040, 1052051772, -1669278967⟩,
   ⟨2, 6, 5, 4897079040, -143157924, 485105803, -819990108⟩,
   ⟨2, 7, 6, 1680552468, -164374812, 193822776, -164373744⟩]
def cert9_8 : List Row :=
  [⟨3, 0, 0, 1534890251208600, -3258115767460125, 351605152931175, 1998136329187050⟩,
   ⟨3, 4, 3, 35606813914922679, -12417594423537069, 28083647157251400, 16094573188245747⟩,
   ⟨3, 5, 4, 1854071384150700, 479231614590300, 527769329373000, 30047791573800⟩,
   ⟨3, 7, 6, 34708973638292811, -11648724230302471, 27508213651885997, 10485165910260736⟩,
   ⟨3, 8, 7, 2947176314492553, -160433744295825, 493664835002625, 899900696623500⟩]
def cert9_9 : List Row :=
  [⟨0, 1, 0, 17290330523339940, 7141052700616560, -16925324601377940, 5588240665238220⟩,
   ⟨0, 2, 1, 130253986363579914, -81907328888272800, 23020923498143340, 34646853010855074⟩,
   ⟨0, 7, 6, 7411445245438410, -3270453060779520, 1315846348673010, 1710965259196875⟩,
   ⟨0, 8, 7, 17700962185547190, -1730736413303150, -1731953099709690, 2042208133377390⟩,
   ⟨3, 4, 3, 850997242677282294, -338962271385128858, 728352611603162520, 404181536685189558⟩,
   ⟨3, 5, 4, 35803430885252580, 23385929420105340, 14780835460737720, -9393427401692070⟩,
   ⟨3, 7, 6, 737048591175335802, -325641097657081266, 662894554993627440, 273746607421941180⟩,
   ⟨3, 8, 7, 28545288127038210, -1553100197948310, 4782329060482710, 8716341416452560⟩]
def cert9_10 : List Row :=
  [⟨1, 0, 0, 63883056380582463024, 26383869722779055149, -62537300219887077091, 20650693478762290944⟩,
   ⟨3, 0, 0, 20144169953126082864, -14692275516889034064, 2864371204513762944, 11550599378735850888⟩,
   ⟨1, 2, 1, 144655730027518409700, 29625826362020048160, 43420733941068678545, -101935353173235683075⟩,
   ⟨1, 4, 3, 26803987667292531696, 12666989883538485768, -14934324163490764032, 4319756357563142496⟩,
   ⟨1, 6, 5, 65929256760480793680, 7586253109146872160, -7812577615767020096, -4408687968934385136⟩,
   ⟨1, 8, 7, 27380883163665983952, 6323037568495351704, -12085419326171999808, 4864945801186847376⟩,
   ⟨3, 4, 3, 66352261903264008672, 1074912520052411040, 17150654582534080608, 18887662108681958592⟩,
   ⟨3, 5, 4, 85288508578460691504, 37771188645266124048, 29365386187471221888, -9679625908989948912⟩,
   ⟨3, 7, 6, 167403706109470931100, 48850520785403457120, 166600738867028973366, -5845721146378959336⟩,
   ⟨3, 8, 7, 105469909770048363540, -5741115502783524864, 17668232011783184832, 32206389728505584592⟩]
def cert9_11 : List Row :=
  [⟨0, 2, 1, 4081783876363731265728, -3995775394785430143823, 1319462028131611972608, 1685776416750921943825⟩,
   ⟨0, 7, 6, 3482901306625850997888, -828285045603576777216, 113686182729902694912, 475658525956876502240⟩,
   ⟨0, 8, 7, 4212533960072880938496, -499187688453983937408, -281691535779594804864, 484702576368706760064⟩,
   ⟨1, 2, 1, 4081783876363731265728, 1319462028131611972608, 1685797327932650028096, -3995805957281801959296⟩,
   ⟨1, 4, 3, 1421955169704709575936, 695365187873388684288, -843812646816203448384, 242186684637929775744⟩,
   ⟨1, 6, 5, 4178899968753657795648, 481959183928313355264, -408718444033924856832, -408765473618617315200⟩,
   ⟨1, 8, 7, 6422423555309460578880, 1599936646137607770655, -3616210038153380784090, 1108879224407014220160⟩,
   ⟨3, 4, 3, 7106374041897460057728, -1500855136290423897984, 4128092340757571938752, 2766382069043901532224⟩,
   ⟨3, 5, 4, 4813188062344668534528, 1754948144119661050560, 1534491538990324474560, -279661425373703685312⟩,
   ⟨3, 7, 6, 8326907922389257673472, 3717571095977102844480, 6945443148877189297816, -1135244783806900030832⟩,
   ⟨3, 8, 7, 6739088661977591023104, -366846437129406089856, 1128889851619295525760, 2057818669539092940480⟩]
def cert9_12 : List Row :=
  [⟨2, 0, 0, 46544389296552944874, -45563591230212899844, 15045832058742253692, 19222753262700405726⟩,
   ⟨3, 0, 0, 14676896097364011588, -10704339161115193440, 2087605950474771342, 8415259218927464022⟩,
   ⟨2, 1, 1, 403129668731241459084, 148969587635507082722, 165560595338054186609, -410493540906181230563⟩,
   ⟨2, 5, 4, 455908408345284376944, 140946527949353914788, 271897820853787605876, -402481853387644730238⟩,
   ⟨2, 6, 5, 19949822390442478842, 3545162811976136274, 4607152771225125429, -8805098402189172468⟩,
   ⟨2, 7, 6, 47652496250974214292, -4661064188116664328, 5495067312077338380, -4660940467136993556⟩,
   ⟨3, 4, 3, 48343601643415146684, 783339382785492918, 12495757086258136614, 13761277470618346746⟩,
   ⟨3, 5, 4, 48343601643415146684, 12495757086258136614, 13761277470618346746, 783339382785492918⟩,
   ⟨3, 7, 6, 137673568855568572134, -104797328442087779990, 114529933672499854278, 75178204606422148720⟩,
   ⟨3, 8, 7, 76845203730170892324, -4183006322668801320, 12872716717053262608, 23465106585828123678⟩]
def cert9_13 : List Row :=
  [⟨0, 1, 0, 2595386707999281504, 1071899710842940056, -2540719207612893384, 838989040412705952⟩,
   ⟨0, 7, 6, 1112452214759327904, -491002124160042264, 197682708293766696, 256905833712353826⟩,
   ⟨0, 8, 7, 2657091863607825336, -259902522362434160, -259890553561035936, 306389346993136176⟩,
   ⟨2, 1, 1, 47297907434937257406, 8193945189940229882, 12301674002386550281, -29181311981504959333⟩,
   ⟨2, 5, 4, 43913946814880103192, 5002139121561853656, 23130095594755765476, -27442456831893429480⟩,
   ⟨2, 6, 5, 1112452214759327904, 197682708293766696, 256905833712353826, -491002124160042264⟩,
   ⟨2, 7, 6, 2678456174103655176, -179083190920926600, 308148760798675104, -317424581882298704⟩,
   ⟨3, 4, 3, 9225020481806343522, 477178158545093544, 2273916671244383088, 2459786469515604306⟩,
   ⟨3, 5, 4, 2695673294915000400, 696727866993415488, 767377620116453808, 43608327894429144⟩,
   ⟨3, 7, 6, 8099964143457180456, -6724397840097548553, 7399968793682049816, 4796394506612583099⟩,
   ⟨3, 8, 7, 4284926650975377792, -233248001648589312, 717752122720107552, 1308375509247555672⟩]
def cert9_14 : List Row :=
  [⟨1, 0, 0, 186272257064174345064, 76929711955989806355, -182347641966916597509, 60215213445161258484⟩,
   ⟨2, 0, 0, 186272257064174345064, -182353040989916628975, 60215213445161258484, 76933406024358248937⟩,
   ⟨3, 0, 0, 58737487691002904784, -42839973291981225360, 8351261547786353196, 33679864798931745576⟩,
   ⟨1, 4, 3, 82609091731035281412, 86407294714905328710, -133403451653971759260, 14115799346865035820⟩,
   ⟨1, 6, 5, 190705434326649406164, 21994188653320715832, -18652718988815703792, -18653121091061733276⟩,
   ⟨1, 8, 7, 79839411460384195620, 18437560778669427395, -35240240842023977760, 14186167239920195520⟩,
   ⟨2, 5, 4, 310157803188218574732, 105019858311242542668, 128883990421903000362, -177068136652559456304⟩,
   ⟨2, 6, 5, 79839411460384195620, 14186167239920195520, 18437560778669427395, -35240240842023977760⟩,
   ⟨2, 7, 6, 190705434326649406164, -18653121091061733276, 21994188653320715832, -18652718988815703792⟩,
   ⟨3, 4, 3, 193475114597300491956, 3132778598815709844, 50009054236440895596, 55074930641690175216⟩,
   ⟨3, 5, 4, 193475114597300491956, 50009054236440895596, 55074930641690175216, 3132778598815709844⟩,
   ⟨3, 7, 6, 755079238630034072040, -27865685649843241200, 405232101202461364828, 83817276281866040752⟩,
   ⟨3, 8, 7, 307535176280948516472, -16741929115683595824, 51515258290847455104, 93907360639971722844⟩]
def cert9_15 : List Row :=
  [⟨0, 7, 6, 177047747147751480, -78141689234881272, 31458756482617464, 40885409002550112⟩,
   ⟨0, 8, 7, 422893785267954000, -41362769453034744, -41364120983189004, 48771857758688064⟩,
   ⟨1, 4, 3, 130251285862529832, 74685777483887388, -95000676379120512, 18522180152071596⟩,
   ⟨1, 6, 5, 645318565132406256, 87172884031677444, 29447470622580660, -197414765960387976⟩,
   ⟨1, 8, 7, 561920434228035792, 129703212872557389, -207420715479960918, 115935337856546208⟩,
   ⟨2, 5, 4, 181991914758065412, 30368882566222200, 197286014283238062, -306106983414223992⟩,
   ⟨2, 6, 5, 177047747147751480, 31458756482617464, 40885409002550112, -78141689234881272⟩,
   ⟨2, 7, 6, 422893785267954000, -41364120983189004, 48771857758688064, -41362769453034744⟩,
   ⟨3, 4, 3, 429030002474325252, 6947946217019808, 110894670993218112, 122127825727079172⟩,
   ⟨3, 5, 4, 429030002474325252, 110894670993218112, 122127825727079172, 6947946217019808⟩,
   ⟨3, 7, 6, 1417026008411798148, 138465931471997077, 615895494622868398, 36902603848764041⟩,
   ⟨3, 8, 7, 681977250331040664, -37123830277213680, 114240423640975632, 208245388004565912⟩]
def cert9_16 : List Row :=
  [⟨4, 1, 1, 2530425982733200, 1531604194178434, -2231863886226529, 717400534557350⟩,
   ⟨4, 3, 3, 3056629228443400, 49536904975600, 790063086498600, 870082550126000⟩,
   ⟨4, 5, 4, 58701530628473098, 18674760475867737, -3537844876777800, 23845361975687335⟩,
   ⟨4, 6, 5, 4858726228807286, 1483579756157000, -264491689066150, 813857749287750⟩,
   ⟨4, 8, 7, 57221347688657282, 8499912719069470, -7058576236757856, 23257576886044200⟩]
def cert9_17 : List Row :=
  [⟨0, 1, 0, 497111585370342918822, 205306235488874112978, -486636293094404184732, 160695145880691944676⟩,
   ⟨0, 2, 1, 4305576499370895354452, -2696185904247589692173, 757620310897529238390, 1139652448688285251743⟩,
   ⟨0, 3, 2, 4869273291184393046032, -2467951111092553993368, 1040400204652002496478, 2074480825082572417216⟩,
   ⟨0, 7, 6, 213071607260385615126, -94041762975248661804, 37863672345744113022, 49206124578300291987⟩,
   ⟨0, 8, 7, 508946584458257806476, -49780597402893715468, -49781918789494275384, 58689385863868669140⟩,
   ⟨4, 1, 1, 156754771037822275164, 89878133859911664666, -114326368680443932320, 22296416804547742626⟩,
   ⟨4, 3, 3, 516327850008985497252, 8366359261445108154, 133459385963251236042, 146975619694013302038⟩,
   ⟨4, 5, 4, 516327850008985497252, 146975619694013302038, 8366359261445108154, 133459385963251236042⟩,
   ⟨4, 6, 5, 820735681179973346172, 250616164742094508434, -44676080964930759960, 137485456613598394224⟩,
   ⟨4, 8, 7, 1470405501323299758602, 573264391233756307180, -776657011034279791590, 809067176803729007934⟩]
def cert9_18 : List Row :=
  [⟨1, 0, 0, 130253986363579914, 34646853010855074, -81907328888272800, 23020923498143340⟩,
   ⟨1, 2, 1, 17290330523339940, 5588240665238220, 7141052700616560, -16925324601377940⟩,
   ⟨1, 6, 5, 17700962185547190, 2042208133377390, -1730736413303150, -1731953099709690⟩,
   ⟨1, 8, 7, 7411445245438410, 1710965259196875, -3270453060779520, 1315846348673010⟩,
   ⟨4, 3, 3, 35803430885252580, -9393427401692070, 23385929420105340, 14780835460737720⟩,
   ⟨4, 5, 4, 850997242677282294, 404181536685189558, -338962271385128858, 728352611603162520⟩,
   ⟨4, 6, 5, 28545288127038210, 8716341416452560, -1553100197948310, 4782329060482710⟩,
   ⟨4, 8, 7, 737048591175335802, 273746607421941180, -325641097657081266, 662894554993627440⟩]
def cert9_19 : List Row :=
  [⟨0, 2, 1, 47297907434937257406, -29181311981504959333, 8193945189940229882, 12301674002386550281⟩,
   ⟨0, 3, 2, 43913946814880103192, -27442456831893429480, 5002139121561853656, 23130095594755765476⟩,
   ⟨0, 7, 6, 1112452214759327904, -491002124160042264, 197682708293766696, 256905833712353826⟩,
   ⟨0, 8, 7, 2678456174103655176, -317424581882298704, -179083190920926600, 308148760798675104⟩,
   ⟨1, 2, 1, 2595386707999281504, 838989040412705952, 1071899710842940056, -2540719207612893384⟩,
   ⟨1, 6, 5, 2657091863607825336, 306389346993136176, -259902522362434160, -259890553561035936⟩,
   ⟨1, 8, 7, 1112452214759327904, 256905833712353826, -491002124160042264, 197682708293766696⟩,
   ⟨4, 3, 3, 2695673294915000400, 43608327894429144, 696727866993415488, 767377620116453808⟩,
   ⟨4, 5, 4, 9225020481806343522, 2459786469515604306, 477178158545093544, 2273916671244383088⟩,
   ⟨4, 6, 5, 4284926650975377792, 1308375509247555672, -233248001648589312, 717752122720107552⟩,
   ⟨4, 8, 7, 8099964143457180456, 4796394506612583099, -6724397840097548553, 7399968793682049816⟩]
def cert9_20 : List Row :=
  [⟨2, 0, 0, 144655730027518409700, -101935353173235683075, 29625826362020048160, 43420733941068678545⟩,
   ⟨2, 1, 1, 63883056380582463024, 20650693478762290944, 26383869722779055149, -62537300219887077091⟩,
   ⟨4, 1, 1, 20144169953126082864, 11550599378735850888, -14692275516889034064, 2864371204513762944⟩,
   ⟨2, 5, 4, 26803987667292531696, 4319756357563142496, 12666989883538485768, -14934324163490764032⟩,
   ⟨2, 6, 5, 27380883163665983952, 4864945801186847376, 6323037568495351704, -12085419326171999808⟩,
   ⟨2, 7, 6, 65929256760480793680, -4408687968934385136, 7586253109146872160, -7812577615767020096⟩,
   ⟨4, 3, 3, 85288508578460691504, -9679625908989948912, 37771188645266124048, 29365386187471221888⟩,
   ⟨4, 5, 4, 66352261903264008672, 18887662108681958592, 1074912520052411040, 17150654582534080608⟩,
   ⟨4, 6, 5, 105469909770048363540, 32206389728505584592, -5741115502783524864, 17668232011783184832⟩,
   ⟨4, 8, 7, 167403706109470931100, -5845721146378959336, 48850520785403457120, 166600738867028973366⟩]
def cert9_21 : List Row :=
  [⟨0, 1, 0, 186272257064174345064, 76932622317977674365, -182351895572898866139, 60215213445161258484⟩,
   ⟨0, 3, 2, 310157803188218574732, -295097611031839924308, 99843596098104995136, 195145980888106000194⟩,
   ⟨0, 7, 6, 79839411460384195620, -35240240842023977760, 14186167239920195520, 18437560778669427395⟩,
   ⟨0, 8, 7, 190705434326649406164, -18652718988815703792, -18653121091061733276, 21994188653320715832⟩,
   ⟨2, 1, 1, 186272257064174345064, 60215213445161258484, 76930667905321730487, -182349039123632486625⟩,
   ⟨4, 1, 1, 58737487691002904784, 33679864798931745576, -42839973291981225360, 8351261547786353196⟩,
   ⟨2, 5, 4, 82609091731035281412, 4841311042194987360, 56849197266273628398, -73030614128366943048⟩,
   ⟨2, 6, 5, 79839411460384195620, 14186167239920195520, 18437560778669427395, -35240240842023977760⟩,
   ⟨2, 7, 6, 190705434326649406164, -18653121091061733276, 21994188653320715832, -18652718988815703792⟩,
   ⟨4, 3, 3, 193475114597300491956, 3132778598815709844, 50009054236440895596, 55074930641690175216⟩,
   ⟨4, 5, 4, 193475114597300491956, 55074930641690175216, 3132778598815709844, 50009054236440895596⟩,
   ⟨4, 6, 5, 307535176280948516472, 93907360639971722844, -16741929115683595824, 51515258290847455104⟩,
   ⟨4, 8, 7, 755079238630034072040, 79438207788067911544, 6603323084296186248, 578921370295689157348⟩]
def cert9_22 : List Row :=
  [⟨1, 0, 0, 4081783876363731265728, 1685776416750921943825, -3995775394785430143823, 1319462028131611972608⟩,
   ⟨2, 0, 0, 4081783876363731265728, -3995805957281801959296, 1319462028131611972608, 1685797327932650028096⟩,
   ⟨1, 6, 5, 4212533960072880938496, 484702576368706760064, -499187688453983937408, -281691535779594804864⟩,
   ⟨1, 8, 7, 3482901306625850997888, 475658525956876502240, -828285045603576777216, 113686182729902694912⟩,
   ⟨2, 5, 4, 1421955169704709575936, 242186684637929775744, 695365187873388684288, -843812646816203448384⟩,
   ⟨2, 6, 5, 6422423555309460578880, 1108879224407014220160, 1599936646137607770655, -3616210038153380784090⟩,
   ⟨2, 7, 6, 4178899968753657795648, -408765473618617315200, 481959183928313355264, -408718444033924856832⟩,
   ⟨4, 3, 3, 4813188062344668534528, -279661425373703685312, 1754948144119661050560, 1534491538990324474560⟩,
   ⟨4, 5, 4, 7106374041897460057728, 2766382069043901532224, -1500855136290423897984, 4128092340757571938752⟩,
   ⟨4, 6, 5, 6739088661977591023104, 2057818669539092940480, -366846437129406089856, 1128889851619295525760⟩,
   ⟨4, 8, 7, 8326907922389257673472, -1135244783806900030832, 3717571095977102844480, 6945443148877189297816⟩]
def cert9_23 : List Row :=
  [⟨0, 3, 2, 181991914758065412, -306106983414223992, 30368882566222200, 197286014283238062⟩,
   ⟨0, 7, 6, 177047747147751480, -78141689234881272, 31458756482617464, 40885409002550112⟩,
   ⟨0, 8, 7, 422893785267954000, -41362769453034744, -41364120983189004, 48771857758688064⟩,
   ⟨1, 6, 5, 422893785267954000, 48771857758688064, -41362769453034744, -41364120983189004⟩,
   ⟨1, 8, 7, 177047747147751480, 40885409002550112, -78141689234881272, 31458756482617464⟩,
   ⟨2, 5, 4, 130251285862529832, 18522180152071596, 74685777483887388, -95000676379120512⟩,
   ⟨2, 6, 5, 561920434228035792, 115935337856546208, 129703212872557389, -207420715479960918⟩,
   ⟨2, 7, 6, 645318565132406256, -197414765960387976, 87172884031677444, 29447470622580660⟩,
   ⟨4, 3, 3, 429030002474325252, 6947946217019808, 110894670993218112, 122127825727079172⟩,
   ⟨4, 5, 4, 429030002474325252, 122127825727079172, 6947946217019808, 110894670993218112⟩,
   ⟨4, 6, 5, 681977250331040664, 208245388004565912, -37123830277213680, 114240423640975632⟩,
   ⟨4, 8, 7, 1417026008411798148, 36902603848764041, 138465931471997077, 615895494622868398⟩]
def cert9_24 : List Row :=
  [⟨3, 0, 0, 67944802170960, -49548195084960, 9688879731960, 38945059728120⟩,
   ⟨4, 1, 1, 67944802170960, 38945059728120, -49548195084960, 9688879731960⟩,
   ⟨3, 5, 4, 223764064189380, 57826668273660, 63700251666480, 3617999393580⟩,
   ⟨3, 7, 6, 67822158123720, -14165387456220, 43661280817440, 14751945943020⟩,
   ⟨3, 8, 7, 355667736996000, -19377759463920, 59561720824320, 108601303831020⟩,
   ⟨4, 5, 4, 26521312234371669, 9359631461667357, -3388292086920039, 11037167065292940⟩,
   ⟨4, 6, 5, 4870449602298423, 1488653445399120, -365050006609860, 728711249743620⟩,
   ⟨4, 8, 7, 29145870316498221, 5724602493052421, -6095698471924256, 11637953444346067⟩]
def cert9_25 : List Row :=
  [⟨0, 1, 0, 306272394601344557568, 80594591075786036275, -190842194606639910061, 53614908737086632000⟩,
   ⟨0, 2, 1, 29190066560017509120, -28575642159662063232, 9436223937727247232, 12055715487519070848⟩,
   ⟨0, 7, 6, 29947791219880774656, -6615368144402085120, 501550908277368768, 3807190170839315728⟩,
   ⟨0, 8, 7, 29884974667767757824, -2923259860051069760, -2922932690508814464, 3446076788575032768⟩,
   ⟨4, 1, 1, 135314705320452383232, 167014712021433195114, -242067754084838331117, -11617136106401050368⟩,
   ⟨3, 5, 4, 30318801480798280320, 7836364876098849792, 8630704075169294976, 490754313382944000⟩,
   ⟨3, 7, 6, 10390250322943690368, 6345453272041465920, 13319072065213100160, -1976630351442137664⟩,
   ⟨3, 8, 7, 48192967004515152768, -2623572559345218624, 8072677511943130944, 14715758841100958784⟩,
   ⟨4, 5, 4, 30665274026046638784, 8956180870662487488, 0, 8664758157089259264⟩,
   ⟨4, 6, 5, 96779695124996854464, 34997653104591268416, -13543837540742488512, 12753780831997523136⟩,
   ⟨4, 8, 7, 234553674422898362688, -13613281842624092360, 57581185097847585408, 100448124734383061668⟩]
def cert9_26 : List Row :=
  [⟨1, 0, 0, 118768350979638089730, 49051631996897600070, -116266815430848302220, 38393270140027953150⟩,
   ⟨3, 0, 0, 44519737973623182270, -66191801485181512140, 6503043077499068100, 43857998321377341465⟩,
   ⟨1, 2, 1, 118768350979638089730, 38393270140027953150, 49051631996897600070, -116266815430848302220⟩,
   ⟨1, 6, 5, 198235201916462307597, 26118182987901974970, -25358097119964618438, -9273560943363026310⟩,
   ⟨1, 8, 7, 196248654113846934600, 62086036978109598831, -102168055060376506461, 68889535900543047690⟩,
   ⟨3, 5, 4, 123360037356986580150, 31885480315756987920, 35115400717022816190, 1998380390968691730⟩,
   ⟨3, 7, 6, 123842623278796121700, 130550171949712748428, 250753224966449920984, -46600137484111728952⟩,
   ⟨3, 8, 7, 298502138146784512941, -14460172916122623690, 49444627359665628090, 88121771571346252740⟩,
   ⟨4, 5, 4, 124772985646087959180, 36441669282463465020, 0, 35252506025956018800⟩,
   ⟨4, 6, 5, 196088109147070440300, 59875463780710397820, -10673851241072679660, 32846929220731445820⟩,
   ⟨4, 8, 7, 39143256129987699690, -6563168536609765080, 21798643425475586670, 46643116029585165090⟩]
def cert9_27 : List Row :=
  [⟨0, 2, 1, 24692484509364449904, -24172549561072654897, 7982224474804189848, 10198103478259462399⟩,
   ⟨0, 7, 6, 10583449869850822944, -4671269628342001776, 1880336675527059960, 2443972708680843858⟩,
   ⟨0, 8, 7, 25483304642335870176, -3019786514567187256, -1704020239483573032, 2932283682132505176⟩,
   ⟨1, 2, 1, 24692484509364449904, 7982224474804189848, 10198057244050283878, -24172481987997701674⟩,
   ⟨1, 6, 5, 25303640425861177800, 2917404657993814296, -2536537066291277032, -2382875715811344432⟩,
   ⟨1, 8, 7, 82969831918102977792, 8823233046091387973, -16108827055881079842, -1861737895353696360⟩,
   ⟨3, 5, 4, 36700204875401326392, 18464125004908447536, 13356358933592136168, -5729912195809857888⟩,
   ⟨3, 7, 6, 8463560905690839816, 4950251330942455776, 10482644481311192232, -1518452931910378296⟩,
   ⟨3, 8, 7, 52066327726297834824, -4759055870760277968, 7917435077047331472, 17165186197600733712⟩,
   ⟨4, 5, 4, 31565105759025767376, 10597908399829072560, -2995519534721941416, 13150081533774999744⟩,
   ⟨4, 6, 5, 40767410213202609384, 12448535545635724752, -2219206450285744752, 6829078223137795632⟩,
   ⟨4, 8, 7, 8687118243374670288, 2694575098664593704, -3283428651805609944, 5301768276219027816⟩]
def cert9_28 : List Row :=
  [⟨2, 0, 0, 14664049435693738080, -14355094074825624120, 4740171113569551660, 6056322114431829240⟩,
   ⟨3, 0, 0, 4624105593386539260, -3372532400746388880, 657428267893777380, 2651431392397233810⟩,
   ⟨2, 1, 1, 14664049435693738080, 4740171113569551660, 6056322114431829240, -14355094074825624120⟩,
   ⟨4, 1, 1, 4624105593386539260, 2651431392397233810, -3372532400746388880, 657428267893777380⟩,
   ⟨2, 5, 4, 55855841944655172420, 20312295071457048660, 22599269703299220750, -31700257026746948640⟩,
   ⟨2, 6, 5, 6285224264386747680, 1116716112046555020, 1451394724113959625, -2773965932373996360⟩,
   ⟨2, 7, 6, 15012798689196027720, -1468505176791733080, 1731310676063268300, -1468360423875405060⟩,
   ⟨3, 5, 4, 15230836059254115300, 3936831906017130120, 4335551811531961020, 246777403627214460⟩,
   ⟨3, 7, 6, 31381483295663268768, 5303365232933788020, 39935132870880246624, 1839478304751500772⟩,
   ⟨3, 8, 7, 24210438470746507980, -1317896347030443180, 4055612123941117740, 7392820942704637440⟩,
   ⟨4, 5, 4, 15230836059254115300, 4335551811531961020, 246777403627214460, 3936831906017130120⟩,
   ⟨4, 6, 5, 24210438470746507980, 7392820942704637440, -1317896347030443180, 4055612123941117740⟩,
   ⟨4, 8, 7, 50353198620892539372, 11683027202112443075, -13554414613231105289, 21074518527844641298⟩]
def cert9_29 : List Row :=
  [⟨0, 1, 0, 425870450179664490, 175887260096888340, -416907016418242350, 137671901784717300⟩,
   ⟨0, 7, 6, 182533798305208350, -80563557340686420, 32427592200753750, 42149906165862495⟩,
   ⟨0, 8, 7, 436005750031651800, -42647661719052390, -42643401936825690, 50282895382189470⟩,
   ⟨2, 1, 1, 425870450179664490, 137671901784717300, 175887260096888340, -416907016418242350⟩,
   ⟨4, 1, 1, 134290486653162840, 76999978431001080, -97944746760290430, 19098733613409450⟩,
   ⟨2, 5, 4, 1613940575654837430, 180306358178866920, 681001411390254045, -696231586478528100⟩,
   ⟨2, 6, 5, 182533798305208350, 32427592200753750, 42149906165862495, -80563557340686420⟩,
   ⟨2, 7, 6, 436005750031651800, -42643401936825690, 50282895382189470, -42647661719052390⟩,
   ⟨3, 5, 4, 442339194246309360, 114332980942850670, 125915514025170870, 7165379683532070⟩,
   ⟨3, 7, 6, 679440802875544710, 384738844955094630, 727934069749459302, -124621567045294212⟩,
   ⟨3, 8, 7, 703119964928791410, -38277977110903530, 117779645915101170, 214701969768356070⟩,
   ⟨4, 5, 4, 442339194246309360, 125915514025170870, 7165379683532070, 114332980942850670⟩,
   ⟨4, 6, 5, 703119654339102000, 214701969768356070, -38277977110903530, 117779645915101170⟩,
   ⟨4, 8, 7, 2138112967526245710, 402935602281139910, -411973940007266312, 886872332422755082⟩]
def cert9_30 : List Row :=
  [⟨1, 0, 0, 4125395557658764833444, 1703743278630708908164, -4038451689433087463680, 1333612842582325244940⟩,
   ⟨2, 0, 0, 4125395557658764833444, -4038656721765714537255, 1333612842582325244940, 1703883563910927432189⟩,
   ⟨3, 0, 0, 1300867194837658468020, -948820589461976779548, 184982017636853453016, 745923950301690275934⟩,
   ⟨1, 6, 5, 7063311830159213897268, 977364908816761781316, 490943771736787782556, -2405445855930399294012⟩,
   ⟨1, 8, 7, 5642013322165057990152, 651447888709033535119, -1128612730852505686788, -16372823872333388460⟩,
   ⟨2, 5, 4, 1300867194837658468020, 184982017636853453016, 745923950301690275934, -948820589461976779548⟩,
   ⟨2, 6, 5, 1768203193970978280516, 314172865625718038940, 408332048951891940876, -780458532661567407648⟩,
   ⟨2, 7, 6, 4223570716651737491040, -413089435511022774504, 487106956262175224976, -413118856578178809344⟩,
   ⟨3, 5, 4, 4284922467992216942892, 1107544304662069137864, 1219752545182370691492, 69383702674076963172⟩,
   ⟨3, 7, 6, 7667718510873472367316, -1936627035012415325580, 8731880475072580239196, 2187288300703479655576⟩,
   ⟨3, 8, 7, 6811156515131717272524, -370767230407066657164, 1140933235386847570668, 2079781121473534046568⟩,
   ⟨4, 5, 4, 4284922467992216942892, 1219752545182370691492, 69383702674076963172, 1107544304662069137864⟩,
   ⟨4, 6, 5, 6811151476544389474500, 2079781121473534046568, -370767230407066657164, 1140933235386847570668⟩,
   ⟨4, 8, 7, 2374800872380673404668, -707811010298419883856, 2060566222513927692564, 4066453391718364634988⟩]
def cert9_31 : List Row :=
  [⟨0, 7, 6, 62465301325092684018, -27570714961381167576, 11097874503268867314, 14424675313683279645⟩,
   ⟨0, 8, 7, 149207603366799491514, -14593970782456526318, -14594377376197200582, 17207148753770021046⟩,
   ⟨1, 6, 5, 149207603366799491514, 17207148753770021046, -14593970782456526318, -14594377376197200582⟩,
   ⟨1, 8, 7, 419159214965571778698, 50725641602858307332, -77633266511888670063, 6856390248990113832⟩,
   ⟨2, 5, 4, 49420655991475440672, 7112544305614900152, 37319705489196330564, -52569216270821772522⟩,
   ⟨2, 6, 5, 62465301325092684018, 11097874503268867314, 14424675313683279645, -27570714961381167576⟩,
   ⟨2, 7, 6, 149207603366799491514, -14594377376197200582, 17207148753770021046, -14593970782456526318⟩,
   ⟨3, 5, 4, 151374239762417475804, 39127532149436110380, 43090680890737423944, 2450540475043789128⟩,
   ⟨3, 7, 6, 210506328425981944356, 34521028364467036392, 98605728259111839672, -1785025382341993452⟩,
   ⟨3, 8, 7, 240619962516634767066, -13098010762080740496, 40306594204194318000, 73473521908542876120⟩,
   ⟨4, 5, 4, 151374239762417475804, 43090680890737423944, 2450540475043789128, 39127532149436110380⟩,
   ⟨4, 6, 5, 240618313090493029692, 73473521908542876120, -13098010762080740496, 40306594204194318000⟩,
   ⟨4, 8, 7, 98997139034064293022, -2290209814128444280, 33285085041252442398, 140517070388631619856⟩]
def cert9_32 : List Row :=
  [⟨5, 2, 2, 2530425982733200, 717400534557350, 1531604194178434, -2231863886226529⟩,
   ⟨5, 3, 3, 58701530628473098, 23845361975687335, 18674760475867737, -3537844876777800⟩,
   ⟨5, 4, 4, 3056629228443400, 870082550126000, 49536904975600, 790063086498600⟩,
   ⟨5, 6, 5, 57221347688657282, 23257576886044200, 8499912719069470, -7058576236757856⟩,
   ⟨5, 7, 6, 4858726228807286, 813857749287750, 1483579756157000, -264491689066150⟩]
def cert9_33 : List Row :=
  [⟨0, 1, 0, 144655730027518409700, 43420733941068678545, -101935353173235683075, 29625826362020048160⟩,
   ⟨0, 2, 1, 63883056380582463024, -62537300219887077091, 20650693478762290944, 26383869722779055149⟩,
   ⟨0, 3, 2, 26803987667292531696, -14934324163490764032, 4319756357563142496, 12666989883538485768⟩,
   ⟨0, 7, 6, 27380883163665983952, -12085419326171999808, 4864945801186847376, 6323037568495351704⟩,
   ⟨0, 8, 7, 65929256760480793680, -7812577615767020096, -4408687968934385136, 7586253109146872160⟩,
   ⟨5, 2, 2, 20144169953126082864, 2864371204513762944, 11550599378735850888, -14692275516889034064⟩,
   ⟨5, 3, 3, 66352261903264008672, 17150654582534080608, 18887662108681958592, 1074912520052411040⟩,
   ⟨5, 4, 4, 85288508578460691504, 29365386187471221888, -9679625908989948912, 37771188645266124048⟩,
   ⟨5, 6, 5, 167403706109470931100, 166600738867028973366, -5845721146378959336, 48850520785403457120⟩,
   ⟨5, 7, 6, 105469909770048363540, 17668232011783184832, 32206389728505584592, -5741115502783524864⟩]
def cert9_34 : List Row :=
  [⟨1, 0, 0, 4305576499370895354452, 1321479193755556423842, -2966978755991924210618, 763086887264045610882⟩,
   ⟨1, 2, 1, 497111585370342918822, 160695145880691944676, 205306235488874112978, -486636293094404184732⟩,
   ⟨1, 4, 3, 4869273291184393046032, 2261566894548447801328, -2772761304483412336710, 983128803707132705183⟩,
   ⟨1, 6, 5, 508946584458257806476, 58689385863868669140, -49780597402893715468, -49781918789494275384⟩,
   ⟨1, 8, 7, 213071607260385615126, 49206124578300291987, -94041762975248661804, 37863672345744113022⟩,
   ⟨5, 2, 2, 156754771037822275164, 22296416804547742626, 89878133859911664666, -114326368680443932320⟩,
   ⟨5, 3, 3, 516327850008985497252, 133459385963251236042, 146975619694013302038, 8366359261445108154⟩,
   ⟨5, 4, 4, 516327850008985497252, 146975619694013302038, 8366359261445108154, 133459385963251236042⟩,
   ⟨5, 6, 5, 1470405501323299758602, 868880401971373885632, 606434911392093751216, -826141281288623749854⟩,
   ⟨5, 7, 6, 820735681179973346172, 137485456613598394224, 250616164742094508434, -44676080964930759960⟩]
def cert9_35 : List Row :=
  [⟨0, 2, 1, 186272257064174345064, -182345029436426555673, 60215213445161258484, 76927924435128198783⟩,
   ⟨0, 3, 2, 82609091731035281412, -139426943299493429580, 13854030784699841736, 89788024180522674006⟩,
   ⟨0, 7, 6, 79839411460384195620, -35240240842023977760, 14186167239920195520, 18437560778669427395⟩,
   ⟨0, 8, 7, 190705434326649406164, -18652718988815703792, -18653121091061733276, 21994188653320715832⟩,
   ⟨1, 2, 1, 186272257064174345064, 60215213445161258484, 76932433210562269821, -182351619185137890267⟩,
   ⟨1, 4, 3, 310157803188218574732, 128816437244570047050, -173819954709133284552, 100333356633768906648⟩,
   ⟨1, 6, 5, 190705434326649406164, 21994188653320715832, -18652718988815703792, -18653121091061733276⟩,
   ⟨1, 8, 7, 79839411460384195620, 18437560778669427395, -35240240842023977760, 14186167239920195520⟩,
   ⟨5, 2, 2, 58737487691002904784, 8351261547786353196, 33679864798931745576, -42839973291981225360⟩,
   ⟨5, 3, 3, 193475114597300491956, 50009054236440895596, 55074930641690175216, 3132778598815709844⟩,
   ⟨5, 4, 4, 193475114597300491956, 55074930641690175216, 3132778598815709844, 50009054236440895596⟩,
   ⟨5, 6, 5, 755079238630034072040, 400080079425700254892, 84397012763673302776, -29683992006388567848⟩,
   ⟨5, 7, 6, 307535176280948516472, 51515258290847455104, 93907360639971722844, -16741929115683595824⟩]
def cert9_36 : List Row :=
  [⟨2, 0, 0, 17290330523339940, -16925324601377940, 5588240665238220, 7141052700616560⟩,
   ⟨2, 1, 1, 130253986363579914, 23020923498143340, 34646853010855074, -81907328888272800⟩,
   ⟨2, 6, 5, 7411445245438410, 1315846348673010, 1710965259196875, -3270453060779520⟩,
   ⟨2, 7, 6, 17700962185547190, -1731953099709690, 2042208133377390, -1730736413303150⟩,
   ⟨5, 3, 3, 850997242677282294, 728352611603162520, 404181536685189558, -338962271385128858⟩,
   ⟨5, 4, 4, 35803430885252580, 14780835460737720, -9393427401692070, 23385929420105340⟩,
   ⟨5, 6, 5, 737048591175335802, 662894554993627440, 273746607421941180, -325641097657081266⟩,
   ⟨5, 7, 6, 28545288127038210, 4782329060482710, 8716341416452560, -1553100197948310⟩]
def cert9_37 : List Row :=
  [⟨0, 1, 0, 4081783876363731265728, 1685797327932650028096, -3995805957281801959296, 1319462028131611972608⟩,
   ⟨0, 3, 2, 1421955169704709575936, -843812646816203448384, 242186684637929775744, 695365187873388684288⟩,
   ⟨0, 7, 6, 6422423555309460578880, -3616210038153380784090, 1108879224407014220160, 1599936646137607770655⟩,
   ⟨0, 8, 7, 4178899968753657795648, -408718444033924856832, -408765473618617315200, 481959183928313355264⟩,
   ⟨2, 1, 1, 4081783876363731265728, 1319462028131611972608, 1685776416750921943825, -3995775394785430143823⟩,
   ⟨2, 6, 5, 3482901306625850997888, 113686182729902694912, 475658525956876502240, -828285045603576777216⟩,
   ⟨2, 7, 6, 4212533960072880938496, -281691535779594804864, 484702576368706760064, -499187688453983937408⟩,
   ⟨5, 3, 3, 7106374041897460057728, 4128092340757571938752, 2766382069043901532224, -1500855136290423897984⟩,
   ⟨5, 4, 4, 4813188062344668534528, 1534491538990324474560, -279661425373703685312, 1754948144119661050560⟩,
   ⟨5, 6, 5, 8326907922389257673472, 6945443148877189297816, -1135244783806900030832, 3717571095977102844480⟩,
   ⟨5, 7, 6, 6739088661977591023104, 1128889851619295525760, 2057818669539092940480, -366846437129406089856⟩]
def cert9_38 : List Row :=
  [⟨1, 0, 0, 47297907434937257406, 12301674002386550281, -29181311981504959333, 8193945189940229882⟩,
   ⟨2, 0, 0, 2595386707999281504, -2540719207612893384, 838989040412705952, 1071899710842940056⟩,
   ⟨1, 4, 3, 43913946814880103192, 23130095594755765476, -27442456831893429480, 5002139121561853656⟩,
   ⟨1, 6, 5, 2678456174103655176, 308148760798675104, -317424581882298704, -179083190920926600⟩,
   ⟨1, 8, 7, 1112452214759327904, 256905833712353826, -491002124160042264, 197682708293766696⟩,
   ⟨2, 6, 5, 1112452214759327904, 197682708293766696, 256905833712353826, -491002124160042264⟩,
   ⟨2, 7, 6, 2657091863607825336, -259890553561035936, 306389346993136176, -259902522362434160⟩,
   ⟨5, 3, 3, 9225020481806343522, 2273916671244383088, 2459786469515604306, 477178158545093544⟩,
   ⟨5, 4, 4, 2695673294915000400, 767377620116453808, 43608327894429144, 696727866993415488⟩,
   ⟨5, 6, 5, 8099964143457180456, 7399968793682049816, 4796394506612583099, -6724397840097548553⟩,
   ⟨5, 7, 6, 4284926650975377792, 717752122720107552, 1308375509247555672, -233248001648589312⟩]
def cert9_39 : List Row :=
  [⟨0, 3, 2, 130251285862529832, -95000676379120512, 18522180152071596, 74685777483887388⟩,
   ⟨0, 7, 6, 561920434228035792, -207420715479960918, 115935337856546208, 129703212872557389⟩,
   ⟨0, 8, 7, 645318565132406256, 29447470622580660, -197414765960387976, 87172884031677444⟩,
   ⟨1, 4, 3, 181991914758065412, 197286014283238062, -306106983414223992, 30368882566222200⟩,
   ⟨1, 6, 5, 422893785267954000, 48771857758688064, -41362769453034744, -41364120983189004⟩,
   ⟨1, 8, 7, 177047747147751480, 40885409002550112, -78141689234881272, 31458756482617464⟩,
   ⟨2, 6, 5, 177047747147751480, 31458756482617464, 40885409002550112, -78141689234881272⟩,
   ⟨2, 7, 6, 422893785267954000, -41364120983189004, 48771857758688064, -41362769453034744⟩,
   ⟨5, 3, 3, 429030002474325252, 110894670993218112, 122127825727079172, 6947946217019808⟩,
   ⟨5, 4, 4, 429030002474325252, 122127825727079172, 6947946217019808, 110894670993218112⟩,
   ⟨5, 6, 5, 1417026008411798148, 615895494622868398, 36902603848764041, 138465931471997077⟩,
   ⟨5, 7, 6, 681977250331040664, 114240423640975632, 208245388004565912, -37123830277213680⟩]
def cert9_40 : List Row :=
  [⟨3, 0, 0, 6311629415520, -4602704483520, 900033797520, 3617742295440⟩,
   ⟨5, 2, 2, 6311629415520, 900033797520, 3617742295440, -4602704483520⟩,
   ⟨3, 4, 3, 2463657102355878, -207116005341960, 1028655087224427, 813145073624793⟩,
   ⟨3, 7, 6, 2707461447421302, -449456607254317, 1086387433611806, 466224878650045⟩,
   ⟨3, 8, 7, 452433033793026, -17300016728280, 73506892825080, 125759785745880⟩,
   ⟨5, 4, 4, 20786223589560, 5917338329760, 336088569960, 5371720702920⟩,
   ⟨5, 6, 5, 6300236582640, 4055848505280, 1370359659240, -1315872197640⟩,
   ⟨5, 7, 6, 33039215352000, 5532895779840, 10088353515240, -1800067595040⟩]
def cert9_41 : List Row :=
  [⟨0, 1, 0, 118768350979638089730, 49051631996897600070, -116266815430848302220, 38393270140027953150⟩,
   ⟨0, 2, 1, 118768350979638089730, -116266815430848302220, 38393270140027953150, 49051631996897600070⟩,
   ⟨0, 7, 6, 196248654113846934600, -102168055060376506461, 68889535900543047690, 62086036978109598831⟩,
   ⟨0, 8, 7, 198235201916462307597, -25358097119964618438, -9273560943363026310, 26118182987901974970⟩,
   ⟨5, 2, 2, 44519737973623182270, 6503043077499068100, 43857998321377341465, -66191801485181512140⟩,
   ⟨3, 4, 3, 124772985646087959180, 0, 35252506025956018800, 36441669282463465020⟩,
   ⟨3, 7, 6, 39143256129987699690, 21798643425475586670, 46643116029585165090, -6563168536609765080⟩,
   ⟨3, 8, 7, 196088109147070440300, -10673851241072679660, 32846929220731445820, 59875463780710397820⟩,
   ⟨5, 4, 4, 123360037356986580150, 35115400717022816190, 1998380390968691730, 31885480315756987920⟩,
   ⟨5, 6, 5, 123842623278796121700, 250753224966449920984, -46600137484111728952, 130550171949712748428⟩,
   ⟨5, 7, 6, 298502138146784512941, 49444627359665628090, 88121771571346252740, -14460172916122623690⟩]
def cert9_42 : List Row :=
  [⟨1, 0, 0, 234268958353886295840, 96754193268745532520, -229333169581090334760, 75727714507843578180⟩,
   ⟨3, 0, 0, 73873482589619692980, -53878681738105464240, 10502899365368149740, 42358563585564492630⟩,
   ⟨1, 2, 1, 234268958353886295840, 75727714507843578180, 96754193268745532520, -229333169581090334760⟩,
   ⟨1, 4, 3, 892338093085174395660, 357882371874229223580, -356398559449101737425, 108132624697756238580⟩,
   ⟨1, 6, 5, 239840483784359017560, 27658959446839620900, -23458136069294306380, -23460448603432680840⟩,
   ⟨1, 8, 7, 100411073209723916640, 23187096556758008875, -44316142845550856280, 17840359956054095460⟩,
   ⟨5, 2, 2, 73873482589619692980, 10502899365368149740, 42358563585564492630, -53878681738105464240⟩,
   ⟨3, 4, 3, 243323790887879601900, 3942450245176022580, 62893780730993972760, 69263624023567433460⟩,
   ⟨3, 7, 6, 804429325094182343556, 2485553738000112780, 346286187156374354672, 63682152209257808120⟩,
   ⟨3, 8, 7, 386779533627800853540, -21054361947642163140, 64791381939181918020, 118105743515060421120⟩,
   ⟨5, 4, 4, 243323790887879601900, 69263624023567433460, 3942450245176022580, 62893780730993972760⟩,
   ⟨5, 6, 5, 501342240798789053664, 511841047086246027570, 92251984058171172228, -45905484489742757880⟩,
   ⟨5, 7, 6, 386779533627800853540, 64791381939181918020, 118105743515060421120, -21054361947642163140⟩]
def cert9_43 : List Row :=
  [⟨0, 2, 1, 4125395557658764833444, -4038451689433087463680, 1333612842582325244940, 1703743278630708908164⟩,
   ⟨0, 7, 6, 5642013322165057990152, -1128612730852505686788, -16372823872333388460, 651447888709033535119⟩,
   ⟨0, 8, 7, 7063311830159213897268, 490943771736787782556, -2405445855930399294012, 977364908816761781316⟩,
   ⟨1, 2, 1, 4125395557658764833444, 1333612842582325244940, 1703883563910927432189, -4038656721765714537255⟩,
   ⟨1, 4, 3, 1300867194837658468020, 745923950301690275934, -948820589461976779548, 184982017636853453016⟩,
   ⟨1, 6, 5, 4223570716651737491040, 487106956262175224976, -413118856578178809344, -413089435511022774504⟩,
   ⟨1, 8, 7, 1768203193970978280516, 408332048951891940876, -780458532661567407648, 314172865625718038940⟩,
   ⟨5, 2, 2, 1300867194837658468020, 184982017636853453016, 745923950301690275934, -948820589461976779548⟩,
   ⟨3, 4, 3, 4284922467992216942892, 69383702674076963172, 1107544304662069137864, 1219752545182370691492⟩,
   ⟨3, 7, 6, 2374800872380673404668, 2060566222513927692564, 4066453391718364634988, -707811010298419883856⟩,
   ⟨3, 8, 7, 6811151476544389474500, -370767230407066657164, 1140933235386847570668, 2079781121473534046568⟩,
   ⟨5, 4, 4, 4284922467992216942892, 1219752545182370691492, 69383702674076963172, 1107544304662069137864⟩,
   ⟨5, 6, 5, 7667718510873472367316, 8731880475072580239196, 2187288300703479655576, -1936627035012415325580⟩,
   ⟨5, 7, 6, 6811156515131717272524, 1140933235386847570668, 2079781121473534046568, -370767230407066657164⟩]
def cert9_44 : List Row :=
  [⟨2, 0, 0, 306272394601344557568, -190842194606639910061, 53614908737086632000, 80594591075786036275⟩,
   ⟨3, 0, 0, 135314705320452383232, -242067754084838331117, -11617136106401050368, 167014712021433195114⟩,
   ⟨2, 1, 1, 29190066560017509120, 9436223937727247232, 12055715487519070848, -28575642159662063232⟩,
   ⟨2, 6, 5, 29947791219880774656, 501550908277368768, 3807190170839315728, -6615368144402085120⟩,
   ⟨2, 7, 6, 29884974667767757824, -2922932690508814464, 3446076788575032768, -2923259860051069760⟩,
   ⟨3, 4, 3, 30665274026046638784, 0, 8664758157089259264, 8956180870662487488⟩,
   ⟨3, 7, 6, 234553674422898362688, 57581185097847585408, 100448124734383061668, -13613281842624092360⟩,
   ⟨3, 8, 7, 96779695124996854464, -13543837540742488512, 12753780831997523136, 34997653104591268416⟩,
   ⟨5, 4, 4, 30318801480798280320, 8630704075169294976, 490754313382944000, 7836364876098849792⟩,
   ⟨5, 6, 5, 10390250322943690368, 13319072065213100160, -1976630351442137664, 6345453272041465920⟩,
   ⟨5, 7, 6, 48192967004515152768, 8072677511943130944, 14715758841100958784, -2623572559345218624⟩]
def cert9_45 : List Row :=
  [⟨0, 1, 0, 24692484509364449904, 10198057244050283878, -24172481987997701674, 7982224474804189848⟩,
   ⟨0, 7, 6, 82969831918102977792, -16108827055881079842, -1861737895353696360, 8823233046091387973⟩,
   ⟨0, 8, 7, 25303640425861177800, -2536537066291277032, -2382875715811344432, 2917404657993814296⟩,
   ⟨2, 1, 1, 24692484509364449904, 7982224474804189848, 10198103478259462399, -24172549561072654897⟩,
   ⟨2, 6, 5, 10583449869850822944, 1880336675527059960, 2443972708680843858, -4671269628342001776⟩,
   ⟨2, 7, 6, 25483304642335870176, -1704020239483573032, 2932283682132505176, -3019786514567187256⟩,
   ⟨3, 4, 3, 31565105759025767376, -2995519534721941416, 13150081533774999744, 10597908399829072560⟩,
   ⟨3, 7, 6, 8687118243374670288, -3283428651805609944, 5301768276219027816, 2694575098664593704⟩,
   ⟨3, 8, 7, 40767410213202609384, -2219206450285744752, 6829078223137795632, 12448535545635724752⟩,
   ⟨5, 4, 4, 36700204875401326392, 13356358933592136168, -5729912195809857888, 18464125004908447536⟩,
   ⟨5, 6, 5, 8463560905690839816, 10482644481311192232, -1518452931910378296, 4950251330942455776⟩,
   ⟨5, 7, 6, 52066327726297834824, 7917435077047331472, 17165186197600733712, -4759055870760277968⟩]
def cert9_46 : List Row :=
  [⟨1, 0, 0, 425870450179664490, 175887260096888340, -416907016418242350, 137671901784717300⟩,
   ⟨2, 0, 0, 425870450179664490, -416907016418242350, 137671901784717300, 175887260096888340⟩,
   ⟨3, 0, 0, 134290486653162840, -97944746760290430, 19098733613409450, 76999978431001080⟩,
   ⟨1, 4, 3, 1613940575654837430, 681001411390254045, -696231586478528100, 180306358178866920⟩,
   ⟨1, 6, 5, 436005750031651800, 50282895382189470, -42647661719052390, -42643401936825690⟩,
   ⟨1, 8, 7, 182533798305208350, 42149906165862495, -80563557340686420, 32427592200753750⟩,
   ⟨2, 6, 5, 182533798305208350, 32427592200753750, 42149906165862495, -80563557340686420⟩,
   ⟨2, 7, 6, 436005750031651800, -42643401936825690, 50282895382189470, -42647661719052390⟩,
   ⟨3, 4, 3, 442339194246309360, 7165379683532070, 114332980942850670, 125915514025170870⟩,
   ⟨3, 7, 6, 2138112967526245710, -411973940007266312, 886872332422755082, 402935602281139910⟩,
   ⟨3, 8, 7, 703119654339102000, -38277977110903530, 117779645915101170, 214701969768356070⟩,
   ⟨5, 4, 4, 442339194246309360, 125915514025170870, 7165379683532070, 114332980942850670⟩,
   ⟨5, 6, 5, 679440802875544710, 727934069749459302, -124621567045294212, 384738844955094630⟩,
   ⟨5, 7, 6, 703119964928791410, 117779645915101170, 214701969768356070, -38277977110903530⟩]
def cert9_47 : List Row :=
  [⟨0, 7, 6, 419159214965571778698, -77633266511888670063, 6856390248990113832, 50725641602858307332⟩,
   ⟨0, 8, 7, 149207603366799491514, -14593970782456526318, -14594377376197200582, 17207148753770021046⟩,
   ⟨1, 4, 3, 49420655991475440672, 37319705489196330564, -52569216270821772522, 7112544305614900152⟩,
   ⟨1, 6, 5, 149207603366799491514, 17207148753770021046, -14593970782456526318, -14594377376197200582⟩,
   ⟨1, 8, 7, 62465301325092684018, 14424675313683279645, -27570714961381167576, 11097874503268867314⟩,
   ⟨2, 6, 5, 62465301325092684018, 11097874503268867314, 14424675313683279645, -27570714961381167576⟩,
   ⟨2, 7, 6, 149207603366799491514, -14594377376197200582, 17207148753770021046, -14593970782456526318⟩,
   ⟨3, 4, 3, 151374239762417475804, 2450540475043789128, 39127532149436110380, 43090680890737423944⟩,
   ⟨3, 7, 6, 98997139034064293022, 33285085041252442398, 140517070388631619856, -2290209814128444280⟩,
   ⟨3, 8, 7, 240618313090493029692, -13098010762080740496, 40306594204194318000, 73473521908542876120⟩,
   ⟨5, 4, 4, 151374239762417475804, 43090680890737423944, 2450540475043789128, 39127532149436110380⟩,
   ⟨5, 6, 5, 210506328425981944356, 98605728259111839672, -1785025382341993452, 34521028364467036392⟩,
   ⟨5, 7, 6, 240619962516634767066, 40306594204194318000, 73473521908542876120, -13098010762080740496⟩]
def cert9_48 : List Row :=
  [⟨4, 1, 1, 6311629415520, 3617742295440, -4602704483520, 900033797520⟩,
   ⟨5, 2, 2, 6311629415520, 900033797520, 3617742295440, -4602704483520⟩,
   ⟨4, 3, 3, 20786223589560, 336088569960, 5371720702920, 5917338329760⟩,
   ⟨5, 3, 3, 2463657102355878, 1028655087224427, 813145073624793, -207116005341960⟩,
   ⟨4, 6, 5, 33039215352000, 10088353515240, -1800067595040, 5532895779840⟩,
   ⟨4, 8, 7, 6300236582640, 1370359659240, -1315872197640, 4055848505280⟩,
   ⟨5, 6, 5, 2707461447421302, 1086387433611806, 466224878650045, -449456607254317⟩,
   ⟨5, 7, 6, 452433033793026, 73506892825080, 125759785745880, -17300016728280⟩]
def cert9_49 : List Row :=
  [⟨0, 1, 0, 14664049435693738080, 6056322114431829240, -14355094074825624120, 4740171113569551660⟩,
   ⟨0, 2, 1, 14664049435693738080, -14355094074825624120, 4740171113569551660, 6056322114431829240⟩,
   ⟨0, 3, 2, 55855841944655172420, -31700257026746948640, 20312295071457048660, 22599269703299220750⟩,
   ⟨0, 7, 6, 6285224264386747680, -2773965932373996360, 1116716112046555020, 1451394724113959625⟩,
   ⟨0, 8, 7, 15012798689196027720, -1468360423875405060, -1468505176791733080, 1731310676063268300⟩,
   ⟨4, 1, 1, 4624105593386539260, 2651431392397233810, -3372532400746388880, 657428267893777380⟩,
   ⟨5, 2, 2, 4624105593386539260, 657428267893777380, 2651431392397233810, -3372532400746388880⟩,
   ⟨4, 3, 3, 15230836059254115300, 246777403627214460, 3936831906017130120, 4335551811531961020⟩,
   ⟨5, 3, 3, 15230836059254115300, 3936831906017130120, 4335551811531961020, 246777403627214460⟩,
   ⟨4, 6, 5, 24210438470746507980, 7392820942704637440, -1317896347030443180, 4055612123941117740⟩,
   ⟨4, 8, 7, 31381483295663268768, 1839478304751500772, 5303365232933788020, 39935132870880246624⟩,
   ⟨5, 6, 5, 50353198620892539372, 21074518527844641298, 11683027202112443075, -13554414613231105289⟩,
   ⟨5, 7, 6, 24210438470746507980, 4055612123941117740, 7392820942704637440, -1317896347030443180⟩]
def cert9_50 : List Row :=
  [⟨1, 0, 0, 29190066560017509120, 12055715487519070848, -28575642159662063232, 9436223937727247232⟩,
   ⟨1, 2, 1, 306272394601344557568, 53614908737086632000, 80594591075786036275, -190842194606639910061⟩,
   ⟨1, 6, 5, 29884974667767757824, 3446076788575032768, -2923259860051069760, -2922932690508814464⟩,
   ⟨1, 8, 7, 29947791219880774656, 3807190170839315728, -6615368144402085120, 501550908277368768⟩,
   ⟨5, 2, 2, 135314705320452383232, -11617136106401050368, 167014712021433195114, -242067754084838331117⟩,
   ⟨4, 3, 3, 30318801480798280320, 490754313382944000, 7836364876098849792, 8630704075169294976⟩,
   ⟨5, 3, 3, 30665274026046638784, 8664758157089259264, 8956180870662487488, 0⟩,
   ⟨4, 6, 5, 48192967004515152768, 14715758841100958784, -2623572559345218624, 8072677511943130944⟩,
   ⟨4, 8, 7, 10390250322943690368, -1976630351442137664, 6345453272041465920, 13319072065213100160⟩,
   ⟨5, 6, 5, 234553674422898362688, 100448124734383061668, -13613281842624092360, 57581185097847585408⟩,
   ⟨5, 7, 6, 96779695124996854464, 12753780831997523136, 34997653104591268416, -13543837540742488512⟩]
def cert9_51 : List Row :=
  [⟨0, 2, 1, 425870450179664490, -416907016418242350, 137671901784717300, 175887260096888340⟩,
   ⟨0, 3, 2, 1613940575654837430, -696231586478528100, 180306358178866920, 681001411390254045⟩,
   ⟨0, 7, 6, 182533798305208350, -80563557340686420, 32427592200753750, 42149906165862495⟩,
   ⟨0, 8, 7, 436005750031651800, -42647661719052390, -42643401936825690, 50282895382189470⟩,
   ⟨1, 2, 1, 425870450179664490, 137671901784717300, 175887260096888340, -416907016418242350⟩,
   ⟨1, 6, 5, 436005750031651800, 50282895382189470, -42647661719052390, -42643401936825690⟩,
   ⟨1, 8, 7, 182533798305208350, 42149906165862495, -80563557340686420, 32427592200753750⟩,
   ⟨5, 2, 2, 134290486653162840, 19098733613409450, 76999978431001080, -97944746760290430⟩,
   ⟨4, 3, 3, 442339194246309360, 7165379683532070, 114332980942850670, 125915514025170870⟩,
   ⟨5, 3, 3, 442339194246309360, 114332980942850670, 125915514025170870, 7165379683532070⟩,
   ⟨4, 6, 5, 703119964928791410, 214701969768356070, -38277977110903530, 117779645915101170⟩,
   ⟨4, 8, 7, 679440802875544710, -124621567045294212, 384738844955094630, 727934069749459302⟩,
   ⟨5, 6, 5, 2138112967526245710, 886872332422755082, 402935602281139910, -411973940007266312⟩,
   ⟨5, 7, 6, 703119654339102000, 117779645915101170, 214701969768356070, -38277977110903530⟩]
def cert9_52 : List Row :=
  [⟨2, 0, 0, 118768350979638089730, -116266815430848302220, 38393270140027953150, 49051631996897600070⟩,
   ⟨2, 1, 1, 118768350979638089730, 38393270140027953150, 49051631996897600070, -116266815430848302220⟩,
   ⟨4, 1, 1, 44519737973623182270, 43857998321377341465, -66191801485181512140, 6503043077499068100⟩,
   ⟨2, 6, 5, 196248654113846934600, 68889535900543047690, 62086036978109598831, -102168055060376506461⟩,
   ⟨2, 7, 6, 198235201916462307597, -9273560943363026310, 26118182987901974970, -25358097119964618438⟩,
   ⟨4, 3, 3, 123360037356986580150, 1998380390968691730, 31885480315756987920, 35115400717022816190⟩,
   ⟨5, 3, 3, 124772985646087959180, 35252506025956018800, 36441669282463465020, 0⟩,
   ⟨4, 6, 5, 298502138146784512941, 88121771571346252740, -14460172916122623690, 49444627359665628090⟩,
   ⟨4, 8, 7, 123842623278796121700, -46600137484111728952, 130550171949712748428, 250753224966449920984⟩,
   ⟨5, 6, 5, 39143256129987699690, 46643116029585165090, -6563168536609765080, 21798643425475586670⟩,
   ⟨5, 7, 6, 196088109147070440300, 32846929220731445820, 59875463780710397820, -10673851241072679660⟩]
def cert9_53 : List Row :=
  [⟨0, 1, 0, 4125395557658764833444, 1703883563910927432189, -4038656721765714537255, 1333612842582325244940⟩,
   ⟨0, 3, 2, 1300867194837658468020, -948820589461976779548, 184982017636853453016, 745923950301690275934⟩,
   ⟨0, 7, 6, 1768203193970978280516, -780458532661567407648, 314172865625718038940, 408332048951891940876⟩,
   ⟨0, 8, 7, 4223570716651737491040, -413118856578178809344, -413089435511022774504, 487106956262175224976⟩,
   ⟨2, 1, 1, 4125395557658764833444, 1333612842582325244940, 1703743278630708908164, -4038451689433087463680⟩,
   ⟨4, 1, 1, 1300867194837658468020, 745923950301690275934, -948820589461976779548, 184982017636853453016⟩,
   ⟨2, 6, 5, 5642013322165057990152, -16372823872333388460, 651447888709033535119, -1128612730852505686788⟩,
   ⟨2, 7, 6, 7063311830159213897268, -2405445855930399294012, 977364908816761781316, 490943771736787782556⟩,
   ⟨4, 3, 3, 4284922467992216942892, 69383702674076963172, 1107544304662069137864, 1219752545182370691492⟩,
   ⟨5, 3, 3, 4284922467992216942892, 1107544304662069137864, 1219752545182370691492, 69383702674076963172⟩,
   ⟨4, 6, 5, 6811156515131717272524, 2079781121473534046568, -370767230407066657164, 1140933235386847570668⟩,
   ⟨4, 8, 7, 7667718510873472367316, 2187288300703479655576, -1936627035012415325580, 8731880475072580239196⟩,
   ⟨5, 6, 5, 2374800872380673404668, 4066453391718364634988, -707811010298419883856, 2060566222513927692564⟩,
   ⟨5, 7, 6, 6811151476544389474500, 1140933235386847570668, 2079781121473534046568, -370767230407066657164⟩]
def cert9_54 : List Row :=
  [⟨1, 0, 0, 24692484509364449904, 10198103478259462399, -24172549561072654897, 7982224474804189848⟩,
   ⟨2, 0, 0, 24692484509364449904, -24172481987997701674, 7982224474804189848, 10198057244050283878⟩,
   ⟨1, 6, 5, 25483304642335870176, 2932283682132505176, -3019786514567187256, -1704020239483573032⟩,
   ⟨1, 8, 7, 10583449869850822944, 2443972708680843858, -4671269628342001776, 1880336675527059960⟩,
   ⟨2, 6, 5, 82969831918102977792, -1861737895353696360, 8823233046091387973, -16108827055881079842⟩,
   ⟨2, 7, 6, 25303640425861177800, -2382875715811344432, 2917404657993814296, -2536537066291277032⟩,
   ⟨4, 3, 3, 36700204875401326392, -5729912195809857888, 18464125004908447536, 13356358933592136168⟩,
   ⟨5, 3, 3, 31565105759025767376, 13150081533774999744, 10597908399829072560, -2995519534721941416⟩,
   ⟨4, 6, 5, 52066327726297834824, 17165186197600733712, -4759055870760277968, 7917435077047331472⟩,
   ⟨4, 8, 7, 8463560905690839816, -1518452931910378296, 4950251330942455776, 10482644481311192232⟩,
   ⟨5, 6, 5, 8687118243374670288, 5301768276219027816, 2694575098664593704, -3283428651805609944⟩,
   ⟨5, 7, 6, 40767410213202609384, 6829078223137795632, 12448535545635724752, -2219206450285744752⟩]
def cert9_55 : List Row :=
  [⟨0, 3, 2, 49420655991475440672, -52569216270821772522, 7112544305614900152, 37319705489196330564⟩,
   ⟨0, 7, 6, 62465301325092684018, -27570714961381167576, 11097874503268867314, 14424675313683279645⟩,
   ⟨0, 8, 7, 149207603366799491514, -14593970782456526318, -14594377376197200582, 17207148753770021046⟩,
   ⟨1, 6, 5, 149207603366799491514, 17207148753770021046, -14593970782456526318, -14594377376197200582⟩,
   ⟨1, 8, 7, 62465301325092684018, 14424675313683279645, -27570714961381167576, 11097874503268867314⟩,
   ⟨2, 6, 5, 419159214965571778698, 6856390248990113832, 50725641602858307332, -77633266511888670063⟩,
   ⟨2, 7, 6, 149207603366799491514, -14594377376197200582, 17207148753770021046, -14593970782456526318⟩,
   ⟨4, 3, 3, 151374239762417475804, 2450540475043789128, 39127532149436110380, 43090680890737423944⟩,
   ⟨5, 3, 3, 151374239762417475804, 39127532149436110380, 43090680890737423944, 2450540475043789128⟩,
   ⟨4, 6, 5, 240619962516634767066, 73473521908542876120, -13098010762080740496, 40306594204194318000⟩,
   ⟨4, 8, 7, 210506328425981944356, -1785025382341993452, 34521028364467036392, 98605728259111839672⟩,
   ⟨5, 6, 5, 98997139034064293022, 140517070388631619856, -2290209814128444280, 33285085041252442398⟩,
   ⟨5, 7, 6, 240618313090493029692, 40306594204194318000, 73473521908542876120, -13098010762080740496⟩]
def cert9_56 : List Row :=
  [⟨3, 0, 0, 908600418, -1396156212, 132958078, 919691455⟩,
   ⟨4, 1, 1, 908600418, 919691455, -1396156212, 132958078⟩,
   ⟨5, 2, 2, 908600418, 132958078, 919691455, -1396156212⟩,
   ⟨3, 7, 6, 3794542576, -2938958308, 3324915880, 2115253580⟩,
   ⟨3, 8, 7, 16717566514, -686960780, 2730854172, 4727411052⟩,
   ⟨4, 6, 5, 16717566514, 4727411052, -686960780, 2730854172⟩,
   ⟨4, 8, 7, 3794542576, 2115253580, -2938958308, 3324915880⟩,
   ⟨5, 6, 5, 3794542576, 3324915880, 2115253580, -2938958308⟩,
   ⟨5, 7, 6, 16717566514, 2730854172, 4727411052, -686960780⟩]
def cert9_57 : List Row :=
  [⟨0, 1, 0, 1230061611935725647540, 508021204236341389440, -1204164238423176681420, 397639217256257067630⟩,
   ⟨0, 2, 1, 1230061611935725647540, -1204185759810772146105, 397639217256257067630, 508035929396275128435⟩,
   ⟨0, 7, 6, 527221529684527262970, -232694582150839236120, 93679135513145492310, 121750530962661099730⟩,
   ⟨0, 8, 7, 1269464433920113724370, -150433985549831427070, -84882300407224375440, 146078366686570734570⟩,
   ⟨4, 1, 1, 1046314338321810962250, 1359511815551503609125, -2215782106423894174045, 238962128320338187380⟩,
   ⟨5, 2, 2, 504378391868789968530, 79362405684340781310, 529964123434055357355, -814351500139999522470⟩,
   ⟨3, 7, 6, 398466406090810228710, 108823054176503364390, 393853237590417599610, -9935948827082535180⟩,
   ⟨3, 8, 7, 3220426775310891177108, -154525237285565514060, 532967200511430810300, 948193413998150540500⟩,
   ⟨4, 6, 5, 2030881780423171016418, 620137106273469837360, -110556969233547490500, 340193572751672099460⟩,
   ⟨4, 8, 7, 679424275242308901690, 289130854484203275390, -382511206070486756340, 498969849489019299930⟩,
   ⟨5, 6, 5, 387219819436404750180, 249174728931552214560, 84178221616609728300, -80809986144808813200⟩,
   ⟨5, 7, 6, 3383582065354650809958, 559416392853798824190, 993199270656945484440, -160554171291251053470⟩]
def cert9_58 : List Row :=
  [⟨1, 0, 0, 1230061611935725647540, 508035929396275128435, -1204185759810772146105, 397639217256257067630⟩,
   ⟨3, 0, 0, 504378391868789968530, -814351500139999522470, 79362405684340781310, 529964123434055357355⟩,
   ⟨1, 2, 1, 1230061611935725647540, 397639217256257067630, 508021204236341389440, -1204164238423176681420⟩,
   ⟨1, 6, 5, 1269464433920113724370, 146078366686570734570, -150433985549831427070, -84882300407224375440⟩,
   ⟨1, 8, 7, 527221529684527262970, 121750530962661099730, -232694582150839236120, 93679135513145492310⟩,
   ⟨5, 2, 2, 1046314338321810962250, 238962128320338187380, 1359511815551503609125, -2215782106423894174045⟩,
   ⟨3, 7, 6, 387219819436404750180, -80809986144808813200, 249174728931552214560, 84178221616609728300⟩,
   ⟨3, 8, 7, 3383582065354650809958, -160554171291251053470, 559416392853798824190, 993199270656945484440⟩,
   ⟨4, 6, 5, 3220426775310891177108, 948193413998150540500, -154525237285565514060, 532967200511430810300⟩,
   ⟨4, 8, 7, 398466406090810228710, -9935948827082535180, 108823054176503364390, 393853237590417599610⟩,
   ⟨5, 6, 5, 679424275242308901690, 498969849489019299930, 289130854484203275390, -382511206070486756340⟩,
   ⟨5, 7, 6, 2030881780423171016418, 340193572751672099460, 620137106273469837360, -110556969233547490500⟩]
def cert9_59 : List Row :=
  [⟨0, 2, 1, 316447429896236560740, -309784562937454517523, 102292650247630730160, 130696846595742284481⟩,
   ⟨0, 7, 6, 135635092914233842020, -59863078412010237000, 24100272431194912680, 31321884324519073285⟩,
   ⟨0, 8, 7, 323975535008768495580, -31687440807113825760, -31688671291767721140, 37364897000187109080⟩,
   ⟨1, 2, 1, 316447429896236560740, 102292650247630730160, 130694178930042251160, -309780664041431391900⟩,
   ⟨1, 6, 5, 323975535008768495580, 37364897000187109080, -31687440807113825760, -31688671291767721140⟩,
   ⟨1, 8, 7, 135635092914233842020, 31321884324519073285, -59863078412010237000, 24100272431194912680⟩,
   ⟨5, 2, 2, 285111907700136813660, 66168081778570164120, 374139297795417524136, -611237472268921897971⟩,
   ⟨3, 7, 6, 102141915877528546110, 21787576524198545970, 96586277665190905410, 525042451883880840⟩,
   ⟨3, 8, 7, 804663535362279022248, -47339205604663059360, 136913421706730683560, 253134687757030625910⟩,
   ⟨4, 6, 5, 522459824299712722878, 159532950619862964690, -28441422290137813320, 87516121946252257440⟩,
   ⟨4, 8, 7, 318152881626535557420, 99872661428747964120, -129381769903137520860, 148477661246939923080⟩,
   ⟨5, 6, 5, 199611066281889386670, 353976677698551899354, -62541782951961336304, 180463494582623378490⟩,
   ⟨5, 7, 6, 522459713989455596718, 87516121946252257440, 159532950619862964690, -28441422290137813320⟩]
def cert9_60 : List Row :=
  [⟨2, 0, 0, 1230061611935725647540, -1204164238423176681420, 397639217256257067630, 508021204236341389440⟩,
   ⟨3, 0, 0, 1046314338321810962250, -2215782106423894174045, 238962128320338187380, 1359511815551503609125⟩,
   ⟨2, 1, 1, 1230061611935725647540, 397639217256257067630, 508035929396275128435, -1204185759810772146105⟩,
   ⟨4, 1, 1, 504378391868789968530, 529964123434055357355, -814351500139999522470, 79362405684340781310⟩,
   ⟨2, 6, 5, 527221529684527262970, 93679135513145492310, 121750530962661099730, -232694582150839236120⟩,
   ⟨2, 7, 6, 1269464433920113724370, -84882300407224375440, 146078366686570734570, -150433985549831427070⟩,
   ⟨3, 7, 6, 679424275242308901690, -382511206070486756340, 498969849489019299930, 289130854484203275390⟩,
   ⟨3, 8, 7, 2030881780423171016418, -110556969233547490500, 340193572751672099460, 620137106273469837360⟩,
   ⟨4, 6, 5, 3383582065354650809958, 993199270656945484440, -160554171291251053470, 559416392853798824190⟩,
   ⟨4, 8, 7, 387219819436404750180, 84178221616609728300, -80809986144808813200, 249174728931552214560⟩,
   ⟨5, 6, 5, 398466406090810228710, 393853237590417599610, -9935948827082535180, 108823054176503364390⟩,
   ⟨5, 7, 6, 3220426775310891177108, 532967200511430810300, 948193413998150540500, -154525237285565514060⟩]
def cert9_61 : List Row :=
  [⟨0, 1, 0, 316447429896236560740, 130694178930042251160, -309780664041431391900, 102292650247630730160⟩,
   ⟨0, 7, 6, 135635092914233842020, -59863078412010237000, 24100272431194912680, 31321884324519073285⟩,
   ⟨0, 8, 7, 323975535008768495580, -31687440807113825760, -31688671291767721140, 37364897000187109080⟩,
   ⟨2, 1, 1, 316447429896236560740, 102292650247630730160, 130696846595742284481, -309784562937454517523⟩,
   ⟨4, 1, 1, 285111907700136813660, 374139297795417524136, -611237472268921897971, 66168081778570164120⟩,
   ⟨2, 6, 5, 135635092914233842020, 24100272431194912680, 31321884324519073285, -59863078412010237000⟩,
   ⟨2, 7, 6, 323975535008768495580, -31688671291767721140, 37364897000187109080, -31687440807113825760⟩,
   ⟨3, 7, 6, 318152881626535557420, -129381769903137520860, 148477661246939923080, 99872661428747964120⟩,
   ⟨3, 8, 7, 522459824299712722878, -28441422290137813320, 87516121946252257440, 159532950619862964690⟩,
   ⟨4, 6, 5, 522459713989455596718, 159532950619862964690, -28441422290137813320, 87516121946252257440⟩,
   ⟨4, 8, 7, 199611066281889386670, -62541782951961336304, 180463494582623378490, 353976677698551899354⟩,
   ⟨5, 6, 5, 102141915877528546110, 96586277665190905410, 525042451883880840, 21787576524198545970⟩,
   ⟨5, 7, 6, 804663535362279022248, 136913421706730683560, 253134687757030625910, -47339205604663059360⟩]
def cert9_62 : List Row :=
  [⟨1, 0, 0, 316447429896236560740, 130696846595742284481, -309784562937454517523, 102292650247630730160⟩,
   ⟨2, 0, 0, 316447429896236560740, -309780664041431391900, 102292650247630730160, 130694178930042251160⟩,
   ⟨3, 0, 0, 285111907700136813660, -611237472268921897971, 66168081778570164120, 374139297795417524136⟩,
   ⟨1, 6, 5, 323975535008768495580, 37364897000187109080, -31687440807113825760, -31688671291767721140⟩,
   ⟨1, 8, 7, 135635092914233842020, 31321884324519073285, -59863078412010237000, 24100272431194912680⟩,
   ⟨2, 6, 5, 135635092914233842020, 24100272431194912680, 31321884324519073285, -59863078412010237000⟩,
   ⟨2, 7, 6, 323975535008768495580, -31688671291767721140, 37364897000187109080, -31687440807113825760⟩,
   ⟨3, 7, 6, 199611066281889386670, 180463494582623378490, 353976677698551899354, -62541782951961336304⟩,
   ⟨3, 8, 7, 522459713989455596718, -28441422290137813320, 87516121946252257440, 159532950619862964690⟩,
   ⟨4, 6, 5, 804663535362279022248, 253134687757030625910, -47339205604663059360, 136913421706730683560⟩,
   ⟨4, 8, 7, 102141915877528546110, 525042451883880840, 21787576524198545970, 96586277665190905410⟩,
   ⟨5, 6, 5, 318152881626535557420, 148477661246939923080, 99872661428747964120, -129381769903137520860⟩,
   ⟨5, 7, 6, 522459824299712722878, 87516121946252257440, 159532950619862964690, -28441422290137813320⟩]
def cert9_63 : List Row :=
  [⟨0, 7, 6, 17820331287141897360, -7865525533635044352, 3166108120309939728, 4115160246330140392⟩,
   ⟨0, 8, 7, 42566091813415786896, -4163587606853561424, -4163131581486351600, 4909037073785887056⟩,
   ⟨1, 6, 5, 42566091813415786896, 4909037073785887056, -4163587606853561424, -4163131581486351600⟩,
   ⟨1, 8, 7, 17820331287141897360, 4115160246330140392, -7865525533635044352, 3166108120309939728⟩,
   ⟨2, 6, 5, 17820331287141897360, 3166108120309939728, 4115160246330140392, -7865525533635044352⟩,
   ⟨2, 7, 6, 42566091813415786896, -4163131581486351600, 4909037073785887056, -4163587606853561424⟩,
   ⟨3, 7, 6, 48313075499449725552, -3918929997345490848, 22737880834449034464, 6292822918862572848⟩,
   ⟨3, 8, 7, 68643127859274596376, -3736443846233692944, 11499111872693809692, 20960963294108346577⟩,
   ⟨4, 6, 5, 68643314889491358156, 20960954849748432181, -3736443846233692944, 11499105911969164236⟩,
   ⟨4, 8, 7, 48313075499449725552, 6292822918862572848, -3918929997345490848, 22737880834449034464⟩,
   ⟨5, 6, 5, 48313555629074672916, 22737880834449034464, 6292843794063657516, -3918929997345490848⟩,
   ⟨5, 7, 6, 68643522416170230816, 11499110959147054620, 20960961999917110225, -3736443846233692944⟩]
def cert9_64 : List Row :=
  [⟨6, 1, 1, 4585826314299888, 746154037172887, -31466263870273, -996553109289956⟩,
   ⟨6, 2, 2, 85473004419936, -2060456236272, 9083879678412, -16917916451184⟩,
   ⟨6, 4, 4, 28846387307808, 8805447502992, -1570751390880, 4829652892512⟩,
   ⟨6, 5, 5, 1825339817695968, 730122205337280, 345934420130219, -359300571894193⟩,
   ⟨6, 7, 6, 2594881297733760, -118471613728608, 143315884887552, -248030884334016⟩,
   ⟨6, 8, 7, 119441783705328, 4388864180400, -8066270377872, -4804651313280⟩]
def cert9_65 : List Row :=
  [⟨0, 1, 0, 115204359454539515622, 47580449283081801095, -112780892939165243279, 37243226031337868850⟩,
   ⟨0, 2, 1, 115204359454539515622, -112780233596904828762, 37243226031337868850, 47579998154166780636⟩,
   ⟨0, 3, 2, 36325845204843878838, -26494445374010056674, 5167370761623226926, 20828345655425193585⟩,
   ⟨0, 7, 6, 146495910597495189276, -29997541184914098180, 227315603025059472, 17302297581870723583⟩,
   ⟨0, 8, 7, 912341214324840758430, -105586530967307481940, -72314776212347044530, 83928168002609457912⟩,
   ⟨6, 1, 1, 882618727137750144780, 119588303227165662582, -121185879064604266742, -27687852289891618902⟩,
   ⟨6, 2, 2, 49380255549997294230, 8771946752449169982, 11402313016024858158, -21793883440027576878⟩,
   ⟨6, 4, 4, 190206330831218513196, 58079136572902695096, -10355037559230834162, 31860239734492342866⟩,
   ⟨6, 5, 5, 36264957096890737908, 23336382174840480438, 7884921736297035738, -7570421422173855630⟩,
   ⟨6, 7, 6, 787572106081374205200, -31673993757223911786, 28938667993271856864, -53183732693470164324⟩,
   ⟨6, 8, 7, 787579557959484177426, 28938667993271856864, -53183732693470164324, -31673993757223911786⟩]
def cert9_66 : List Row :=
  [⟨1, 0, 0, 612177726199467744, 156948276521597511, -373133990706160233, 104712241589188548⟩,
   ⟨1, 2, 1, 3674473589367504, 1188197001984468, 1517150756963100, -3596823230421540⟩,
   ⟨1, 4, 3, 674166858729847536, 266296368512394606, -340098107294395759, 199186434238663182⟩,
   ⟨1, 8, 7, 97697337464032404, 42187586525453460, -72113741843005548, 52865243431079604⟩,
   ⟨6, 2, 2, 1574983695602100, 279834312427908, 363589259341322, -694457927177112⟩,
   ⟨6, 4, 4, 15458281834695588, 5772498382020720, -2440858452905208, 1921006105333560⟩,
   ⟨6, 5, 5, 10116523179658140, 22902460585722816, -4412056449281628, 12107595591121632⟩,
   ⟨6, 7, 6, 25116308342722360, -1009454666297532, 923432300996208, -1696587087913704⟩,
   ⟨6, 8, 7, 25117693467351072, 923432300996208, -1696587087913704, -1009454666297532⟩]
def cert9_67 : List Row :=
  [⟨0, 2, 1, 173378492219296672, -106630661813119483, 29935972861514356, 44925707211214965⟩,
   ⟨0, 3, 2, 45222562228747904, -114048809370299639, 12908643204192736, 67792244452445150⟩,
   ⟨0, 7, 6, 3114503426178144, -1374591969406656, 553139110812288, 719115243254408⟩,
   ⟨0, 8, 7, 216630010897144768, -24696958759133408, -18395315354351936, 18069898937170080⟩,
   ⟨1, 2, 1, 7265798693144992, 2348777269046208, 3000986071347264, -7113066252099808⟩,
   ⟨1, 4, 3, 4503543058926912, 2011227316416864, -2251083545494784, 660464609925120⟩,
   ⟨1, 8, 7, 3114503426178144, 719115243254408, -1374591969406656, 553139110812288⟩,
   ⟨6, 2, 2, 3114503426178144, 553139110812288, 719115243254408, -1374591969406656⟩,
   ⟨6, 4, 4, 130015375983317440, 36211348207082048, -5015403131618880, 21135595971217728⟩,
   ⟨6, 5, 5, 2287546695834400, 1471597708989408, 497292759964000, -477460874258368⟩,
   ⟨6, 7, 6, 49671754554149728, -1997905445023488, 1824828335190432, -3353921847276000⟩,
   ⟨6, 8, 7, 49671754554149728, 1824828335190432, -3353921847276000, -1997905445023488⟩]
def cert9_68 : List Row :=
  [⟨2, 0, 0, 1443335289286324, -1412845593542544, 466492344879834, 596092067800460⟩,
   ⟨2, 1, 1, 63711418439906972, 22666039815926052, 25254928022754262, -62734425281796198⟩,
   ⟨6, 1, 1, 47225317406481326, 7674021882588320, 11838390366181488, -28509811278771068⟩,
   ⟨2, 5, 4, 98109665553591972, 36599297961293289, 50177668998486366, -75512897824090542⟩,
   ⟨2, 7, 6, 1477812099088906, -144474250601296, 170507760044062, -144574766081770⟩,
   ⟨6, 4, 4, 2383121526558066, 727765583791918, -129698474971618, 399277051819338⟩,
   ⟨6, 5, 5, 454296466582322, 292466543019182, 98739706985626, -94752592926824⟩,
   ⟨6, 7, 6, 9867169151050526, -396835116911352, 362559338069718, -666317120062146⟩,
   ⟨6, 8, 7, 9867169151050526, 362559338069718, -666317120062146, -396835116911352⟩]
def cert9_69 : List Row :=
  [⟨0, 1, 0, 773638570040880319776, 319528160355796897428, -757353558561329564604, 250076887041355247412⟩,
   ⟨0, 3, 2, 243959237226285916104, -177928829128424917620, 34695403646027005728, 139880859386559661188⟩,
   ⟨0, 7, 6, 2264473568677777901136, -1277336822575184653296, 366628168494647953740, 554357338025115581369⟩,
   ⟨0, 8, 7, 5494562573864050813896, 38666691068410945116, -1411182649350930694680, 606738743395960675500⟩,
   ⟨2, 1, 1, 773638570040880319776, 250076887041355247412, 319528160355796897428, -757353558561329564604⟩,
   ⟨6, 1, 1, 5796871098519161150028, 885565712432078367228, -810254769423065327460, -124593262430848634808⟩,
   ⟨2, 5, 4, 483667713078720841440, 98945087384572048620, 588110312817418677090, -942637417972181923145⟩,
   ⟨2, 7, 6, 792048962207356570332, -77461509630244068252, 91333926816528044880, -77479289520160433400⟩,
   ⟨6, 4, 4, 1277296350120954469152, 390036077411462531280, -69534414095224653036, 213965689265245916460⟩,
   ⟨6, 5, 5, 243557138177408119680, 156703743619804092096, 52949701461230819784, -50836808322407119320⟩,
   ⟨6, 7, 6, 5288837511250290493188, -212710396856354308296, 194332829102031347244, -357150119485385609460⟩,
   ⟨6, 8, 7, 5288837511250290493188, 194332829102031347244, -357150119485385609460, -212710396856354308296⟩]
def cert9_70 : List Row :=
  [⟨1, 0, 0, 6770678329527676740, 1735979620359491855, -4127115691136429525, 1158184405701296820⟩,
   ⟨2, 0, 0, 42530420185705452, -41627917900597644, 13747043735660004, 17561473036533888⟩,
   ⟨1, 4, 3, 7356255077558192124, 2905056437901455700, -3675406342701384971, 2121863733296944359⟩,
   ⟨1, 8, 7, 1034267618733547968, 446406907818213727, -763033449834183528, 559309675083329940⟩,
   ⟨2, 5, 4, 13408605378744576, 1901701243620024, 7691780838987000, -9782480126079276⟩,
   ⟨2, 7, 6, 43884173613367164, -2933132426600376, 5044343129263284, -5202434515940332⟩,
   ⟨6, 4, 4, 124932102038495136, 44270960306984796, -16116112234068000, 17029990598399856⟩,
   ⟨6, 5, 5, 148880644818320184, 341709927698943804, -66099183277232028, 180967824276349572⟩,
   ⟨6, 7, 6, 290744809804597016, -11700297481933368, 10678075505943912, -19629424701094824⟩,
   ⟨6, 8, 7, 290734664702586720, 10678075505943912, -19629424701094824, -11700297481933368⟩]
def cert9_71 : List Row :=
  [⟨0, 3, 2, 11027641461026190, -8044844066829570, 1567601550234720, 6324341986600365⟩,
   ⟨0, 7, 6, 4213344513675102960, -742531487083055670, 91225701326159400, 512877999539334275⟩,
   ⟨0, 8, 7, 202198827736525620, 49466537807406720, -120237216127378350, 32854315823669340⟩,
   ⟨1, 4, 3, 83442124184368950, 120841739529419145, -201842030071037290, 22599589015883880⟩,
   ⟨1, 8, 7, 14990189824119510, 3463601110414445, -6618762100991040, 2667099859774350⟩,
   ⟨2, 5, 4, 11027641461026190, 1567601550234720, 6324341986600365, -8044844066829570⟩,
   ⟨2, 7, 6, 3998320662016320486, -947391763482845188, 411267810796454150, -32069471682056122⟩,
   ⟨6, 4, 4, 57761762677398780, 17635517440140600, -3146089222346070, 9672639467440950⟩,
   ⟨6, 5, 5, 11016755339149560, 7086865341686130, 2393526883918170, -2296971715968930⟩,
   ⟨6, 7, 6, 239157211507684470, -9623331738940920, 8789765835244680, -16155004864918920⟩,
   ⟨6, 8, 7, 2043603984268556864, 8789765835244680, -16155004864918920, -9623331738940920⟩]
def cert9_72 : List Row :=
  [⟨3, 0, 0, 5356559781358705920, -3907970898178767420, 762923478474767610, 3071593720779118080⟩,
   ⟨6, 1, 1, 1400699550951709542534, 234626331865451105580, 231853814512900955960, -664185474946464479814⟩,
   ⟨6, 2, 2, 397380121520327795850, -17869148645626308030, 35223779980523149015, -57325490737040766240⟩,
   ⟨3, 4, 3, 193315992324531061986, -74271591896010677220, 161205409093077689340, 90576766953511646574⟩,
   ⟨3, 5, 4, 17846615040776842320, 5041089313466185980, 5212400694433552620, 0⟩,
   ⟨3, 7, 6, 34882020306972919080, 9847185319216515270, 18126675558191630430, -2472958162019935590⟩,
   ⟨3, 8, 7, 28047899864770675890, -1525846956949535220, 4697972574077682900, 8562769842796969800⟩,
   ⟨6, 4, 4, 28047899864770675890, 8562769842796969800, -1525846956949535220, 4697972574077682900⟩,
   ⟨6, 5, 5, 881241498830128792356, 344454237004048125666, 278375900270126388966, -371730441028821684810⟩,
   ⟨6, 7, 6, 116131761221332136280, -4670894376653535030, 4266669097823323620, -7841694487614067080⟩,
   ⟨6, 8, 7, 116131761221332136280, 4266669097823323620, -7841694487614067080, -4670894376653535030⟩]
def cert9_73 : List Row :=
  [⟨0, 1, 0, 10844175789288981720, 4478260455109548625, -10615381058887959655, 3505735777431089160⟩,
   ⟨0, 2, 1, 10844175789288981720, -10616606400981311000, 3505735777431089160, 4479098847068157440⟩,
   ⟨0, 7, 6, 34894160315586944820, -8577083273691146760, 124698429389947140, 4389318250826581170⟩,
   ⟨0, 8, 7, 80267976247757051376, -6092605926160483492, -9362582695932267648, 12410204559721261020⟩,
   ⟨6, 1, 1, 62119836313152597000, 9384912229304282580, -8271622763666178300, -1989336147792802200⟩,
   ⟨6, 2, 2, 4648040118899534700, 825762174555502800, 1073317055420774115, -2051476836686120340⟩,
   ⟨3, 4, 3, 11263312650616396020, 182251550646845820, 2911437242713113660, 3206292726253891680⟩,
   ⟨3, 5, 4, 11263312650616396020, 2911437242713113660, 3206292726253891680, 182251550646845820⟩,
   ⟨3, 7, 6, 3413984424702699960, -712324138454948880, 2196610794638299620, 742061731038853680⟩,
   ⟨3, 8, 7, 17904025330135219800, -974649596937479820, 2999165274091915740, 5467129467802063740⟩,
   ⟨6, 4, 4, 17904025330135219800, 5467129467802063740, -974649596937479820, 2999165274091915740⟩,
   ⟨6, 5, 5, 3413984424702699960, 2196610794638299620, 742061731038853680, -712324138454948880⟩,
   ⟨6, 7, 6, 74134208136343154436, -2981501912069338140, 2724061915225591560, -5006287446143563440⟩,
   ⟨6, 8, 7, 74134675952935162740, 2724061915225591560, -5006287446143563440, -2981501912069338140⟩]
def cert9_74 : List Row :=
  [⟨1, 0, 0, 1132372136912522233728, 467675815268710198458, -1108518396933279451350, 366043877759551405260⟩,
   ⟨3, 0, 0, 799422637142190544560, -819838000187488421370, -14254937705313254334, 634054940436514536996⟩,
   ⟨1, 2, 1, 8000243531056309030344, 2759369122343577237186, 4762268191846322428124, -10122751434173797077764⟩,
   ⟨1, 4, 3, 13995694878001343597706, 5527388736712122375543, -5400758936141169902070, 1648128677004258068928⟩,
   ⟨1, 8, 7, 485384210508555836016, 112093475808363605479, -214253862696441928206, 86245954759784714664⟩,
   ⟨6, 2, 2, 485384210508555836016, 86245954759784714664, 112093475808363605479, -214253862696441928206⟩,
   ⟨3, 4, 3, 1189678419144937326528, 0, 336101345293114519272, 347462938640062902888⟩,
   ⟨3, 5, 4, 14259512958837576720510, 8783537831509615658345, 5591299985495737973687, -3130570565504046000798⟩,
   ⟨3, 7, 6, 11706979415087707369608, 2870510830524952145221, 4988296969773362271642, -679698584443041129347⟩,
   ⟨3, 8, 7, 1869617457832542402600, -101790283815327308586, 313183046097371453850, 570913836740435362020⟩,
   ⟨6, 4, 4, 1869617457832542402600, 570913836740435362020, -101790283815327308586, 313183046097371453850⟩,
   ⟨6, 5, 5, 356516708338412396082, 229368394635241408932, 77512975663062327696, -74426534049349101774⟩,
   ⟨6, 7, 6, 7741434033924164367486, -311316378227594991636, 284464291695834776724, -522776559665206684068⟩,
   ⟨6, 8, 7, 7741434033924164367486, 284464291695834776724, -522776559665206684068, -311316378227594991636⟩]
def cert9_75 : List Row :=
  [⟨0, 2, 1, 21600820950568139808, -21146393406069029736, 6982489097403996528, 8921706534709541496⟩,
   ⟨0, 7, 6, 65538918163703174124, -26736399706473745200, 5527955952963069912, 12220958111788834507⟩,
   ⟨0, 8, 7, 206242138396033218864, 13051418277968706317, -66704945839438306912, 33035819133867882269⟩,
   ⟨1, 2, 1, 21600820950568139808, 6982489097403996528, 8921706534709541496, -21146393406069029736⟩,
   ⟨1, 4, 3, 6811850641939471260, 3905729255910797730, -4967677815769388016, 968167921111557804⟩,
   ⟨1, 8, 7, 9258276840337290744, 2138075513500916649, -4086197880054246792, 1645246712313043092⟩,
   ⟨6, 2, 2, 9258276840337290744, 1645246712313043092, 2138075513500916649, -4086197880054246792⟩,
   ⟨3, 4, 3, 22436675630811482832, 363177033555513672, 5798969970465551220, 6386940654023854980⟩,
   ⟨3, 5, 4, 169482824294583627960, 57884361968913532900, 50331416138537731900, -2427263591099664240⟩,
   ⟨3, 7, 6, 6799988075516803728, -1418945445172924020, 4375461999745447380, 1478139254880683076⟩,
   ⟨3, 8, 7, 35664349697195216976, -1941810872879731392, 5973580506994680096, 10889835976008794376⟩,
   ⟨6, 4, 4, 35664349697195216976, 10889835976008794376, -1941810872879731392, 5973580506994680096⟩,
   ⟨6, 5, 5, 6799988075516803728, 4375461999745447380, 1478139254880683076, -1418945445172924020⟩,
   ⟨6, 7, 6, 147672526870240926048, -5939495757318689676, 5425755380706241944, -9971855835916214592⟩,
   ⟨6, 8, 7, 147672526870240926048, 5425755380706241944, -9971855835916214592, -5939495757318689676⟩]
def cert9_76 : List Row :=
  [⟨2, 0, 0, 18225402992490004080, -17841572872161059868, 5891922901511990574, 7526945764603151964⟩,
   ⟨3, 0, 0, 5747007447918409596, -4192103797198094778, 817270936482717948, 3295550696095792806⟩,
   ⟨2, 1, 1, 18225402992490004080, 5891922901511990574, 7526945764603151964, -17841572872161059868⟩,
   ⟨6, 1, 1, 368361498795825589824, 60325300578365731986, 36133580122946833578, -137901762490954086036⟩,
   ⟨2, 5, 4, 372779071863781595166, 93056624073504297276, 147540897039512204841, -177204780678199575740⟩,
   ⟨2, 7, 6, 18660149353270747014, -1825151388502938804, 2151537545245238304, -1825275726086459680⟩,
   ⟨3, 4, 3, 18930397091053371000, 306802987337761530, 4893181261880554104, 5388607066410430632⟩,
   ⟨3, 5, 4, 18930397091053371000, 4893181261880554104, 5388607066410430632, 306802987337761530⟩,
   ⟨3, 7, 6, 150570404582282816670, 57980542428329052378, 104700762449048772006, -17120657482082492184⟩,
   ⟨3, 8, 7, 30091498107013044702, -1638458506846343490, 5040247024271496114, 9188423084609215524⟩,
   ⟨6, 4, 4, 30091498107013044702, 9188423084609215524, -1638458506846343490, 5040247024271496114⟩,
   ⟨6, 5, 5, 5737868635529625210, 3692080205068891944, 1247192458424661672, -1197184422930754566⟩,
   ⟨6, 7, 6, 124598568108686318724, -5010680278307781924, 4578545006780977386, -8414235120816481110⟩,
   ⟨6, 8, 7, 124598568108686318724, 4578545006780977386, -8414235120816481110, -5010680278307781924⟩]
def cert9_77 : List Row :=
  [⟨0, 1, 0, 35954182340641619670, 14849218123477122000, -35197586559488404590, 11623274882220193500⟩,
   ⟨0, 7, 6, 174420214242414148470, -65355871815357625383, 11022618689548938780, 30020420943406174428⟩,
   ⟨0, 8, 7, 239361492779495005920, 6190075373303316514, -67862396215054540716, 27472801389317220090⟩,
   ⟨2, 1, 1, 35954182340641619670, 11623274882220193500, 14848385515012248139, -35196369670193588947⟩,
   ⟨6, 1, 1, 196147456263971009490, 29523118200839291490, -27168072881313671450, -4746050253150034290⟩,
   ⟨2, 5, 4, 17592295796890787280, 3159220551838233960, 19852369731640276740, -31172034960528168630⟩,
   ⟨2, 7, 6, 36810406192213864980, -3601049385870454980, 4245022130897809800, -3600086795818097200⟩,
   ⟨3, 4, 3, 37344643671272432880, 604987847906864730, 9652371750017638950, 10630446946695957150⟩,
   ⟨3, 5, 4, 37344643671272432880, 9652371750017638950, 10630446946695957150, 604987847906864730⟩,
   ⟨3, 7, 6, 11318615130648956130, -2362195988485992120, 7282956336138963480, 2460568506662816550⟩,
   ⟨3, 8, 7, 59361003348799577040, -3231414805765067460, 9943951601465661780, 18126533275949355180⟩,
   ⟨6, 4, 4, 59361003348799577040, 18126533275949355180, -3231414805765067460, 9943951601465661780⟩,
   ⟨6, 5, 5, 11318615130648956130, 7282956336138963480, 2460568506662816550, -2362195988485992120⟩,
   ⟨6, 7, 6, 245795328585340759610, -9886281132740579490, 9030676089059135610, -16597458977779021650⟩,
   ⟨6, 8, 7, 245796856863277234130, 9030676089059135610, -16597458977779021650, -9886281132740579490⟩]
def cert9_78 : List Row :=
  [⟨1, 0, 0, 27571879073749823736, 11387401790910696936, -26991168232314767712, 8912722826586576228⟩,
   ⟨2, 0, 0, 27571879073749823736, -26991168232314767712, 8912722826586576228, 11387401790910696936⟩,
   ⟨3, 0, 0, 82070402952988297848, -99137872068717439309, -9554561125014796044, 76201953117712233150⟩,
   ⟨1, 4, 3, 395710010275317884916, 156129880850972250558, -152368676480043135420, 46514598801964692168⟩,
   ⟨1, 8, 7, 11817975018678333120, 2729369254493371259, -5216209663416643584, 2100407341681766964⟩,
   ⟨2, 5, 4, 85189601244556128012, 23535768927284536692, 124972056128938832850, -209310281669345831348⟩,
   ⟨2, 7, 6, 28227301251509857728, -2760923474191231272, 3255037084885971924, -2761004330615825404⟩,
   ⟨3, 4, 3, 28636515616380759780, 463549882198158756, 7401516250922249148, 8151804107711528880⟩,
   ⟨3, 5, 4, 268868882398938818964, 222916796545063966776, 125600230657477852428, -102469993739540236656⟩,
   ⟨3, 7, 6, 265637658976740894888, 65005654542396739248, 113328607280409193596, -15338201544069492528⟩,
   ⟨3, 8, 7, 45519579640909303776, -2477359993139610348, 7625650259897183052, 13899704526278855592⟩,
   ⟨6, 4, 4, 45519579640909303776, 13899704526278855592, -2477359993139610348, 7625650259897183052⟩,
   ⟨6, 5, 5, 8680098893029258464, 5584672390292103108, 1887051845654903004, -1811749905880715724⟩,
   ⟨6, 7, 6, 188484815653504075860, -7579804667152310208, 6925837905034970592, -12728094933909882912⟩,
   ⟨6, 8, 7, 188484815653504075860, 6925837905034970592, -12728094933909882912, -7579804667152310208⟩]
def cert9_79 : List Row :=
  [⟨0, 7, 6, 4073473729622912020, -1698989890120786540, 344101252438722240, 765996647671508025⟩,
   ⟨0, 8, 7, 7695656877553907178, 722467917592333044, -2930139948799361274, 986498899292712960⟩,
   ⟨1, 4, 3, 276432500370660480, 158503293689751360, -201621542914693440, 39318569456886720⟩,
   ⟨1, 8, 7, 375767458979996160, 86769292837587360, -165837636328351680, 66757756482869760⟩,
   ⟨2, 5, 4, 280295121651874560, 39938046454817280, 170704009108886400, -222793080314555520⟩,
   ⟨2, 7, 6, 897549290354566080, -87783534589101120, 103525538301218880, -87790475507845440⟩,
   ⟨3, 4, 3, 910594747134515520, 14758128480110400, 235364819390205120, 259204385599568640⟩,
   ⟨3, 5, 4, 6496386539033492990, 1583856924414811200, 1707948458259915550, 384002859070131840⟩,
   ⟨3, 7, 6, 275995222489768320, -57611360807542080, 177607699289032320, 60006883111560000⟩,
   ⟨3, 8, 7, 1447426225576457280, -78782898207404160, 242470584954702720, 441978618111750720⟩,
   ⟨6, 4, 4, 1447426225576457280, 441978618111750720, -78782898207404160, 242470584954702720⟩,
   ⟨6, 5, 5, 275995222489768320, 177607699289032320, 60006883111560000, -57611360807542080⟩,
   ⟨6, 7, 6, 5993200660208440518, -241049431841803200, 220200647163552000, -404700678765694080⟩,
   ⟨6, 8, 7, 5993330635507944960, 220200647163552000, -404700678765694080, -241049431841803200⟩]
def cert9_80 : List Row :=
  [⟨4, 1, 1, 13501576412292690, 17813602936084467, -29139986476499626, 3161056898200086⟩,
   ⟨6, 1, 1, 103336480046062797, 9086050415553534, -13449738421874042, -6105082946223474⟩,
   ⟨6, 2, 2, 6213341833663860, 1104138036832752, 1434900577606380, -2742387456724470⟩,
   ⟨4, 3, 3, 33784982086135248, -9881830199534760, 23505272300853111, 14416154986804815⟩,
   ⟨4, 5, 4, 140491694249004936, 40931513134753911, 968173083412362, 30398980642746255⟩,
   ⟨4, 8, 7, 12978752685744096, -4677417473877036, 13190139707665608, 25456230807368490⟩,
   ⟨6, 5, 5, 4563291681965844, 2936329918584498, 991975315619016, -952267749238656⟩,
   ⟨6, 7, 6, 99102545709290604, -3985568898753168, 3641295375186822, -6692041084762818⟩,
   ⟨6, 8, 7, 99102395910711297, 3641295375186822, -6692041084762818, -3985568898753168⟩]
def cert9_81 : List Row :=
  [⟨0, 1, 0, 4281316353057882600, 1768179440116349568, -4191038907607828584, 1383898340302770600⟩,
   ⟨0, 2, 1, 4281316353057882600, -4191038907607828584, 1383898340302770600, 1768179440116349568⟩,
   ⟨0, 3, 2, 1491407798144473440, -885084955054245792, 254057811013158768, 729345271057638480⟩,
   ⟨0, 7, 6, 1834980576183276984, -809904582407494728, 326035774277391024, 423747384365435130⟩,
   ⟨0, 8, 7, 12946578655099131504, -1649052027815903832, -793282552755373296, 1210053259537463880⟩,
   ⟨4, 1, 1, 2434288617768939624, 2883500889784575636, -4589525726002083460, 476091528201129456⟩,
   ⟨6, 1, 1, 31649011762374528900, 2749039711365073896, -4117285484796084200, -1884846665139641280⟩,
   ⟨6, 2, 2, 1834980576183276984, 326035774277391024, 423747384365435130, -809904582407494728⟩,
   ⟨4, 3, 3, 4446774171154687680, 71977963264232256, 1149359976954488376, 1265840159215545144⟩,
   ⟨4, 5, 4, 23527679884904713350, 6213828226843460307, 1334947225455697392, 5756343271465037685⟩,
   ⟨4, 8, 7, 3883150119831377472, 281334647865503232, 632552100889905504, 5405362046321984208⟩,
   ⟨6, 5, 5, 1347756862985772624, 867242959923069576, 292950840905198784, -281202042922127712⟩,
   ⟨6, 7, 6, 29266912307428857810, -1177114191602984712, 1075355999591111568, -1976344076068750080⟩,
   ⟨6, 8, 7, 29268087218087553066, 1075355999591111568, -1976344076068750080, -1177114191602984712⟩]
def cert9_82 : List Row :=
  [⟨1, 0, 0, 17115203827121699796, 4438584723810935103, -10533666236822613381, 2957445624930375600⟩,
   ⟨1, 2, 1, 768983068317890160, 248538726500533560, 317558627756942040, -752697054900476280⟩,
   ⟨1, 8, 7, 329614749817659180, 76109575988747595, -145511989446893580, 58535236630704960⟩,
   ⟨6, 2, 2, 329614749817659180, 58535236630704960, 76109575988747595, -145511989446893580⟩,
   ⟨4, 3, 3, 6356147801800682340, -2397938453829221940, 5231753737731649650, 2958110535687990870⟩,
   ⟨4, 5, 4, 51840633166488924324, 15139131603966882909, 307664036081144820, 10992436841210425521⟩,
   ⟨4, 8, 7, 2901624723869239620, -1294194173356663740, 3541145786977687560, 6683402259818716320⟩,
   ⟨6, 5, 5, 253377324689765220, 301999335762044340, -42500645600642460, 141145449617586960⟩,
   ⟨6, 7, 6, 5256723881535264180, -211364130656436660, 193173024572182440, -354987886663630080⟩,
   ⟨6, 8, 7, 32862302153845496108, 1611303774695563320, -2804498716314662640, -1371683579352184980⟩]
def cert9_83 : List Row :=
  [⟨0, 2, 1, 4369142476097687211, -2681983434008558770, 752898958183560284, 1129571298305834389⟩,
   ⟨0, 3, 2, 2052634869080670336, -1843276197083247696, 745344128118407664, 1200897076611593760⟩,
   ⟨0, 7, 6, 64340740775774232, -28397144525606472, 11430404305148136, 14857254279393988⟩,
   ⟨0, 8, 7, 154932231229988520, -18363600359090448, -10357206881564928, 17818484207429136⟩,
   ⟨1, 2, 1, 150111360263733792, 48532372377596184, 61998893097913464, -146959907511941832⟩,
   ⟨1, 8, 7, 64340740775774232, 14857254279393988, -28397144525606472, 11430404305148136⟩,
   ⟨6, 2, 2, 64340740775774232, 11430404305148136, 14857254279393988, -28397144525606472⟩,
   ⟨4, 3, 3, 155920254254874648, 2521162201433568, 40304525463458256, 44386230778411368⟩,
   ⟨4, 5, 4, 5128692488620673049, 1334526189488379657, 330527771583888648, 1240411803105315456⟩,
   ⟨4, 8, 7, 692348617249084488, 418002918084303040, -587648843168083496, 641141768752399992⟩,
   ⟨6, 5, 5, 47254756397139984, 30407260334857560, 10273513776758232, -9863195369121864⟩,
   ⟨6, 7, 6, 1026232260141638088, -41275513608604968, 37705489526073072, -69297890779944288⟩,
   ⟨6, 8, 7, 3064556866002723168, 152099574084748488, -266885460877430472, -134865142896956472⟩]
def cert9_84 : List Row :=
  [⟨2, 0, 0, 1428012612156238416, -1397946853084308912, 461636987078592864, 589771191210350688⟩,
   ⟨2, 1, 1, 1428012612156238416, 461636987078592864, 589771191210350688, -1397946853084308912⟩,
   ⟨4, 1, 1, 488984624020403280, 380746378491996888, -541294607055144096, 70504759742476752⟩,
   ⟨6, 1, 1, 10466485184679881280, 909461475985764240, -1178055435266645936, -898533515585081376⟩,
   ⟨2, 5, 4, 2142545901096319488, 550669354810044624, 2998500008462369958, -4971635459930908219⟩,
   ⟨2, 7, 6, 1473721441446404304, -98573531126971824, 169577537791307184, -174617554335784560⟩,
   ⟨4, 3, 3, 6007359603652678656, -2119804689687308156, 4716164963024667131, 2729261240817033971⟩,
   ⟨4, 5, 4, 11592082807877233200, 3044151226818650256, 692122649336650224, 2823629646271873824⟩,
   ⟨4, 8, 7, 470623431672047808, -78917190966838224, 262104633975769200, 560820708887836320⟩,
   ⟨6, 5, 5, 449544117193573248, 289285855276960080, 97719746535967248, -93802949429211792⟩,
   ⟨6, 7, 6, 9762274310023220832, -392629968101691936, 358697026523937024, -659227824374188608⟩,
   ⟨6, 8, 7, 9762274310023220832, 358697026523937024, -659227824374188608, -392629968101691936⟩]
def cert9_85 : List Row :=
  [⟨0, 1, 0, 32140659207208860, 13272794635088367, -31461545697266925, 10389694732548516⟩,
   ⟨0, 3, 2, 10135397517604128, -7391724427217592, 1441397666769984, 5811204517294176⟩,
   ⟨0, 7, 6, 36456048801309942, -23519398025314347, 16501950661256676, 13833716513185168⟩,
   ⟨0, 8, 7, 190132211848016592, -20221923052835856, -18015190142114088, 16731160258583232⟩,
   ⟨2, 1, 1, 32140659207208860, 10389694732548516, 13274770758599196, -31464433877782752⟩,
   ⟨4, 1, 1, 10135397517604128, 5811204517294176, -7391724427217592, 1441397666769984⟩,
   ⟨6, 1, 1, 239248126442716335, 20772547387564896, -31127663241845988, -14246345768162508⟩,
   ⟨2, 5, 4, 28084447576907568, 6463482575357808, 36662037426492348, -59820870508429690⟩,
   ⟨2, 7, 6, 33170391875795328, -2217973466667420, 3816738916676532, -3930773542212132⟩,
   ⟨4, 3, 3, 33765652621091160, 0, 9540136772308296, 9861714416318688⟩,
   ⟨4, 5, 4, 33383636625546900, 9503050728873240, 540524125038744, 8629000114278852⟩,
   ⟨4, 8, 7, 11510655101563464, -2210238944239788, 7078129206994692, 14834764435926204⟩,
   ⟨6, 5, 5, 10592676366001884, 12622492700535564, -1776064502580984, 5899011178956588⟩,
   ⟨6, 7, 6, 219725337520760148, -8836543132753644, 8073162768096756, -14837045128436916⟩,
   ⟨6, 8, 7, 219725617033784127, 8073162768096756, -14837045128436916, -8836543132753644⟩]
def cert9_86 : List Row :=
  [⟨1, 0, 0, 1580560413684072489900, 410581921062029005484, -974142258807229906448, 273519370885947099144⟩,
   ⟨2, 0, 0, 80037947545953283656, -78353077773313458192, 25870047690139052400, 33058499538181739160⟩,
   ⟨1, 8, 7, 34307663244461327952, 7922978494503483719, -15143927917073706828, 6096044571086612604⟩,
   ⟨2, 5, 4, 25239879861789511380, 3588639948811596756, 14471849405403311166, -18407533933368171900⟩,
   ⟨2, 7, 6, 943936489588068717510, -17790632796141779112, 146271902978270831916, -133110361157854085852⟩,
   ⟨4, 3, 3, 744573139250009798652, -282998421693436510908, 616124732543229099920, 347472534892525113980⟩,
   ⟨4, 5, 4, 1925534310229932220896, 698514163871697145407, -288079564393602283764, 869869175283718607079⟩,
   ⟨4, 8, 7, 179670797880796505976, -76882205496616588992, 211510856576352262776, 400839805594800681648⟩,
   ⟨6, 5, 5, 25193446442858492568, 16211896552487139504, 5478278214873927540, -5260243030328273988⟩,
   ⟨6, 7, 6, 547150995321541399250, -22002807227741342772, 20104722776336635008, -36947734777967826120⟩,
   ⟨6, 8, 7, 547151508646440958260, 20104722776336635008, -36947734777967826120, -22002807227741342772⟩]
def cert9_87 : List Row :=
  [⟨0, 3, 2, 54765316616767680, -39946819859321760, 7784970913140960, 31404938822298720⟩,
   ⟨0, 7, 6, 74438148518894160, -32853178409509920, 13225433211513600, 17189305949623500⟩,
   ⟨0, 8, 7, 1303383383717647428, -169600084868840832, -77594217808005360, 113122540662571440⟩,
   ⟨1, 8, 7, 74438148518894160, 17189305949623500, -32853178409509920, 13225433211513600⟩,
   ⟨2, 5, 4, 140384967759941520, 31575721792488720, 180710925813085080, -293860108619006160⟩,
   ⟨2, 7, 6, 5068734902561556345, -1023828482202714972, 816039286953142560, -88625924982976332⟩,
   ⟨4, 3, 3, 5560090664394586110, 33980346012763920, 1183449538609838139, 1623018302608656417⟩,
   ⟨4, 5, 4, 180376874323393440, 51349181990789760, 2915606867083680, 46619652070585440⟩,
   ⟨4, 8, 7, 143195372317388160, 70503190080172080, -95959535290357200, 115452020375963040⟩,
   ⟨6, 5, 5, 54675143208507360, 35182658122901520, 11883940406017680, -11406936144930480⟩,
   ⟨6, 7, 6, 1187169603577525463, -47746819673839440, 43618165767063360, -80164159943424480⟩,
   ⟨6, 8, 7, 1187193035352619680, 43618165767063360, -80164159943424480, -47746819673839440⟩]
def cert9_88 : List Row :=
  [⟨3, 0, 0, 58251822677122314240, -68191955456500068765, -5605452278480710656, 52473008958702640074⟩,
   ⟨4, 1, 1, 11206229450807559168, 8940077995135472640, -12799271872736084736, 1617586729236301824⟩,
   ⟨6, 1, 1, 153517629550909688064, 22911526483539902208, -21153463945585171200, -3949295923475046144⟩,
   ⟨6, 2, 2, 13914284690432206080, 2471962378854608640, 3213161500331502720, -6141920709636391680⟩,
   ⟨3, 5, 4, 33718034358192248064, 8715566647337501952, 9598297832106407424, 545818643463405312⟩,
   ⟨3, 7, 6, 81994315274276597400, -8998410569646161664, 35552523323555842560, 11742552144642973224⟩,
   ⟨3, 8, 7, 53597754500952549888, -2917266240009977856, 8978678871614419968, 16366377868132900608⟩,
   ⟨4, 5, 4, 298277352250640279010, 78220238596991374338, 18024871776215496192, 72577516709094388992⟩,
   ⟨4, 8, 7, 10219782052342646784, 2221742566880508672, -2133017182699603200, 6575536805407105536⟩,
   ⟨6, 5, 5, 10219782052342646784, 6575536805407105536, 2221742566880508672, -2133017182699603200⟩,
   ⟨6, 7, 6, 221929470111699018838, -8925946424261298432, 8154053004643273728, -14986052776205102592⟩,
   ⟨6, 8, 7, 221929347389688508362, 8154053004643273728, -14986052776205102592, -8925946424261298432⟩]
def cert9_89 : List Row :=
  [⟨0, 1, 0, 142525116094561200, 58863962164438990, -139523534447340706, 46072129216377264⟩,
   ⟨0, 2, 1, 142525116094561200, -139525552165389260, 46072129216377264, 58865342708366948⟩,
   ⟨0, 7, 6, 198528815525856816, -81685088816355024, 20043892076640432, 38509871128480752⟩,
   ⟨0, 8, 7, 899410424136063840, -113272195135013200, -58915266498728640, 78822373545355440⟩,
   ⟨4, 1, 1, 44943652718764800, 25770654940360512, -32779555406838240, 6389814973493952⟩,
   ⟨6, 1, 1, 780396983751861567, 117483685242779856, -108103542898439868, -18856793423307840⟩,
   ⟨6, 2, 2, 61089171440016720, 10854869167510368, 14107177515066636, -26961306451615536⟩,
   ⟨3, 5, 4, 148035598732253232, 38265612146313552, 42139134805255488, 2398623204881904⟩,
   ⟨3, 7, 6, 44865489844471296, -9364889376290448, 28871411692163040, 9754429353068400⟩,
   ⟨3, 8, 7, 235312024850651187, -12808941024847968, 39416502997583712, 71851222194303552⟩,
   ⟨4, 5, 4, 148035598732253232, 42139134805255488, 2398623204881904, 38265612146313552⟩,
   ⟨4, 8, 7, 45954884904937008, 635710550979504, 9008271262326336, 42886992088916976⟩,
   ⟨6, 5, 5, 44865489844471296, 28871411692163040, 9754429353068400, -9364889376290448⟩,
   ⟨6, 7, 6, 974364769421639962, -39188911098905568, 35798596426424832, -65793599436556992⟩,
   ⟨6, 8, 7, 974348448272689244, 35798596426424832, -65793599436556992, -39188911098905568⟩]
def cert9_90 : List Row :=
  [⟨1, 0, 0, 20800409019977961738, 8590881565529921112, -20362739623757655306, 6724038028650254676⟩,
   ⟨3, 0, 0, 107229963466465115472, -52256187227233500966, 27242423805470791711, 42967485164334602512⟩,
   ⟨1, 2, 1, 20800409019977961738, 6724038028650254676, 8590881565529921112, -20362739623757655306⟩,
   ⟨1, 8, 7, 8914949478870265194, 2058698820111792950, -3934750450785293958, 1583987092180132458⟩,
   ⟨6, 2, 2, 8914949478870265194, 1583987092180132458, 2058698820111792950, -3934750450785293958⟩,
   ⟨3, 5, 4, 114016297007547796680, 27896803526820039387, 30113758260906931491, 6466736293762926090⟩,
   ⟨3, 7, 6, 6547944482514740760, -1366862040148964814, 4213422761659942194, 1423652022946572510⟩,
   ⟨3, 8, 7, 34341660788583184764, -1869497987370722982, 5752405934996189742, 10486114225458005862⟩,
   ⟨4, 5, 4, 235762400506480210314, 66647232165849464813, 4079215544459574792, 68499877197308883995⟩,
   ⟨4, 8, 7, 6547944482514740760, 1423652022946572510, -1366862040148964814, 4213422761659942194⟩,
   ⟨6, 5, 5, 6547944482514740760, 4213422761659942194, 1423652022946572510, -1366862040148964814⟩,
   ⟨6, 7, 6, 142198511111867208768, -5718766134206738340, 5224800534956978430, -9602227202622465138⟩,
   ⟨6, 8, 7, 142198102973545965528, 5224800534956978430, -9602227202622465138, -5718766134206738340⟩]
def cert9_91 : List Row :=
  [⟨0, 2, 1, 559821190464503485224, -548015025236910470064, 180958213930894710240, 231203977391820847512⟩,
   ⟨0, 7, 6, 679826158432763106576, -386949677317818503952, 155068233900827903544, 185755556881044969350⟩,
   ⟨0, 8, 7, 4688868382209516174768, -36818641829088318268, -1059034545511269095346, 631159682653888536120⟩,
   ⟨1, 2, 1, 559821190464503485224, 180958213930894710240, 231224042079421023159, -548044350549556880625⟩,
   ⟨1, 8, 7, 239947248333540872712, 55407134421354299318, -105900257298126373152, 42627570025291594560⟩,
   ⟨6, 2, 2, 239947248333540872712, 42627570025291594560, 55407134421354299318, -105900257298126373152⟩,
   ⟨3, 5, 4, 4239220476448253266152, 923252943849019082911, 1234128001716659110735, 30528862650466186104⟩,
   ⟨3, 7, 6, 176235747839857504176, -36776727080643728640, 113401873787871315528, 38310302063650809024⟩,
   ⟨3, 8, 7, 924262907848304263008, -50317249323971646912, 154816254320228573184, 282219588608621703984⟩,
   ⟨4, 5, 4, 581448413492041132464, 165511625150630266704, 9424036314414955464, 150283080206812327488⟩,
   ⟨4, 8, 7, 176235747839857504176, 38310302063650809024, -36776727080643728640, 113401873787871315528⟩,
   ⟨6, 5, 5, 176235747839857504176, 113401873787871315528, 38310302063650809024, -36776727080643728640⟩,
   ⟨6, 7, 6, 3827036370094169098272, -153918961179557787024, 140608293480483892056, -258419195344500563688⟩,
   ⟨6, 8, 7, 3827036370094169098272, 140608293480483892056, -258419195344500563688, -153918961179557787024⟩]
def cert9_92 : List Row :=
  [⟨2, 0, 0, 1654514223969120433920, -1619671826580924340224, 534827468895675411456, 683331047096567950080⟩,
   ⟨3, 0, 0, 5439810929896297963008, -6600470241297418581381, -649081219413373883136, 5072606695470795629850⟩,
   ⟨2, 1, 1, 1654514223969120433920, 534827468895675411456, 683331047096567950080, -1619671826580924340224⟩,
   ⟨4, 1, 1, 547018976968409417472, 379247958152293636224, -519638049001777305600, 78412049189114344704⟩,
   ⟨6, 1, 1, 6151648436766040336128, 902171597382316445184, -838622211560560627200, -177476379812914710528⟩,
   ⟨2, 5, 4, 627962596139840113152, 91869342253006526208, 635636039124516708096, -964927884838684935168⟩,
   ⟨2, 7, 6, 1693886799220408945152, -165684593316335917824, 195330610214514238464, -165681420922874368512⟩,
   ⟨3, 5, 4, 1718469676153954563840, 444223911633827060736, 489169416686004198144, 27847269805479860736⟩,
   ⟨3, 7, 6, 5045620565843941803096, 1000036763277651171072, 2229433332144529956864, -151999595325063630744⟩,
   ⟨3, 8, 7, 2731630631182035238656, -148696426329739352064, 457563639528261826560, 834085688910545111040⟩,
   ⟨4, 5, 4, 15691882009802110202610, 4113686144393110098450, 950937629673252469248, 3817141191494209522944⟩,
   ⟨4, 8, 7, 520837213730242945536, 113242860444668258304, -108724268714218020864, 335166541606146362112⟩,
   ⟨6, 5, 5, 520837213730242945536, 335166541606146362112, 113242860444668258304, -108724268714218020864⟩,
   ⟨6, 7, 6, 11310817022088458523142, -454883153664632749056, 415605750217190717184, -763801311769920103680⟩,
   ⟨6, 8, 7, 11310909519010010760474, 415605750217190717184, -763801311769920103680, -454883153664632749056⟩]
def cert9_93 : List Row :=
  [⟨0, 1, 0, 46260689284915194474, 19105710540700117950, -45285529945395161268, 14953558310993305080⟩,
   ⟨0, 7, 6, 140849769408658525908, -82115632744462090833, 24047797297220441514, 35443335115307076262⟩,
   ⟨0, 8, 7, 254871191010917769750, -188883621510450822, -62516004123629625642, 28058830052227370550⟩,
   ⟨2, 1, 1, 46260689284915194474, 14953558310993305080, 19105710540700117950, -45285529945395161268⟩,
   ⟨4, 1, 1, 14587246312099844922, 8364580154060150727, -10639774543202283402, 2074095336200413680⟩,
   ⟨6, 1, 1, 244943968575152080080, 36806828929911373410, -33891466506884970126, -6001495214747648616⟩,
   ⟨2, 5, 4, 28187624681975299464, 5698744201963555974, 34043155199630963904, -54466770383142763030⟩,
   ⟨2, 7, 6, 47361297939124768830, -4631588698337859258, 5461226832818024730, -4633181705508520098⟩,
   ⟨3, 5, 4, 48048760183623454332, 12419482154264573850, 13677756961660771518, 777785751075155130⟩,
   ⟨3, 7, 6, 14562156449161936692, -3039218730545283594, 9370227478544126964, 3165758908840820754⟩,
   ⟨3, 8, 7, 76376888098051039884, -4158226617575990652, 12793468699468452996, 23321863929550296726⟩,
   ⟨4, 5, 4, 48048760183623454332, 13677756961660771518, 777785751075155130, 12419482154264573850⟩,
   ⟨4, 8, 7, 15246273378602234430, -2556329774291049834, 8490409618188145032, 18166733424574752402⟩,
   ⟨6, 5, 5, 14562156449161936692, 9370227478544126964, 3165758908840820754, -3039218730545283594⟩,
   ⟨6, 7, 6, 316249255355325736290, -12718887851990278728, 11619473953158700002, -21354818675218291494⟩,
   ⟨6, 8, 7, 316248296673114529878, 11619473953158700002, -21354818675218291494, -12718887851990278728⟩]
def cert9_94 : List Row :=
  [⟨1, 0, 0, 5055150233638202544, 2087851513378764672, -4948694131470244848, 1634057893439870976⟩,
   ⟨2, 0, 0, 5055150233638202544, -4948694131470244848, 1634057893439870976, 2087851513378764672⟩,
   ⟨3, 0, 0, 36630552501706598664, -15669737123414340009, 5476647158482067568, 14880746850984024222⟩,
   ⟨1, 8, 7, 2166771152662456032, 500347286425924476, -956373925980432960, 384929686497554352⟩,
   ⟨2, 5, 4, 1594028668031187696, 226760152585405824, 913954749275850408, -1162578530383001424⟩,
   ⟨2, 7, 6, 5175454284055650672, -506099233680595632, 596976394067876592, -506264090207375280⟩,
   ⟨3, 5, 4, 20814764464132509024, 5115951381421121472, 5529752911110038688, 1116923575997962656⟩,
   ⟨3, 7, 6, 1591432177734408240, -332134383796372080, 1024099047888097104, 345972924472323456⟩,
   ⟨3, 8, 7, 8345985310614764736, -454385801936404800, 1397980922730727104, 2548455226289036064⟩,
   ⟨4, 5, 4, 57645783074361340386, 17463233016270963222, -1065426518445170112, 14651240367639269940⟩,
   ⟨4, 8, 7, 1591432177734408240, 345972924472323456, -332134383796372080, 1024099047888097104⟩,
   ⟨6, 5, 5, 1591432177734408240, 1024099047888097104, 345972924472323456, -332134383796372080⟩,
   ⟨6, 7, 6, 34557972234546589694, -1389771431351203824, 1269776486921467536, -2333595654230536080⟩,
   ⟨6, 8, 7, 34557824760906381266, 1269776486921467536, -2333595654230536080, -1389771431351203824⟩]
def cert9_95 : List Row :=
  [⟨0, 7, 6, 47118810970057801660, -28516713179464702180, 11021115270182592960, 13271484473325014235⟩,
   ⟨0, 8, 7, 128394460448162640606, 9767993043960128988, -45607507584195237198, 16040117907415990080⟩,
   ⟨1, 8, 7, 7207614870922065600, 1664328201106771200, -3181014384373425600, 1280458954722467520⟩,
   ⟨2, 5, 4, 6382471509678559680, 934171312879284480, 6460441137281728800, -9807559831236625920⟩,
   ⟨2, 7, 6, 17354648097024638400, -1160280417123938880, 1997193841328125440, -2056604635320132480⟩,
   ⟨3, 5, 4, 120785851591261009370, 29459228636587780800, 31768384624844550970, 7114073844234551040⟩,
   ⟨3, 7, 6, 5916005330236848000, -2235692485531391040, 3610931420937234240, 1834863934087800000⟩,
   ⟨3, 8, 7, 27763720093251838080, -1511523874950566400, 4650450263288121600, 8477542716679713600⟩,
   ⟨4, 5, 4, 17466153956652139200, 4971787716478080960, 283100988054265920, 4514748360917921280⟩,
   ⟨4, 8, 7, 5865208216406542080, -1081687639734313920, 3500664515305594560, 7382307384338483520⟩,
   ⟨6, 5, 5, 5293430947316635200, 3406504011620149440, 1150665056764755840, -1104527487310188480⟩,
   ⟨6, 7, 6, 114951995336166752946, -4623776312553699840, 4223682668604548160, -7762666261067847360⟩,
   ⟨6, 8, 7, 114958824413965741440, 4223682668604548160, -7762666261067847360, -4623776312553699840⟩]
def cert9_96 : List Row :=
  [⟨6, 1, 1, 26900137930716540, 4325715038236767, -1355278579088437, -4107937597916082⟩,
   ⟨5, 2, 2, 403051983348000, 93183212269560, 527776658717184, -861774356099544⟩,
   ⟨6, 2, 2, 1604182203275820, -51434245636200, 155904853285195, -261923632163760⟩,
   ⟨5, 3, 3, 19927226151338100, 4233188808390360, 5818172054665740, 119953082805360⟩,
   ⟨5, 4, 4, 470969250392760, 134058594461400, 7639940579880, 121757793178560⟩,
   ⟨6, 4, 4, 748593862803360, 228596647272000, -40726297421880, 125427370937400⟩,
   ⟨5, 7, 6, 748593862803360, 125427370937400, 228596647272000, -40726297421880⟩,
   ⟨6, 7, 6, 6254163641312160, -269503415731200, 290945093736600, -515124497523720⟩,
   ⟨6, 8, 7, 3099770537008320, 113920193843520, -209346403291200, -124645329775680⟩]
def cert9_97 : List Row :=
  [⟨0, 1, 0, 8055843410971485360, 3327116480955410220, -7886271949480122660, 2604206566176442920⟩,
   ⟨0, 2, 1, 8055843410971485360, -7886271949480122660, 2604206566176442920, 3327116480955410220⟩,
   ⟨0, 3, 2, 2540146236279705900, -1852611037869271680, 361067313963426840, 1456523869278289770⟩,
   ⟨0, 7, 6, 7244298376076458620, -1903653760621217220, 309339453993334380, 1049858597273797080⟩,
   ⟨0, 8, 7, 79736133894539797356, -10664048162668205739, -3728516741155538640, 8560057957189865589⟩,
   ⟨6, 1, 1, 77462819344792599036, 9422231671955393409, -10517456555138481879, -2990966525820379260⟩,
   ⟨5, 2, 2, 2540146236279705900, 361067313963426840, 1456523869278289770, -1852611037869271680⟩,
   ⟨6, 2, 2, 3452749010851403340, 613540378850566860, 797385532386657060, -1524087741767823540⟩,
   ⟨5, 3, 3, 8367238276619260500, 2162635629080752980, 2381745490301608200, 135657169193090160⟩,
   ⟨5, 4, 4, 8367238276619260500, 2381745490301608200, 135657169193090160, 2162635629080752980⟩,
   ⟨6, 4, 4, 13300250650133497512, 4061493429174941760, -724190039581294440, 2227945326845875560⟩,
   ⟨5, 7, 6, 13300568815886157960, 2227945326845875560, 4061493429174941760, -724190039581294440⟩,
   ⟨6, 7, 6, 55074208883222671472, -2215048626268992360, 2023503835424203440, -3718924820101481760⟩,
   ⟨6, 8, 7, 55072699869085723440, 2023503835424203440, -3718924820101481760, -2215048626268992360⟩]
def cert9_98 : List Row :=
  [⟨1, 0, 0, 39052252889572019130, 10587281387646888950, -25322927085158064764, 7415621071015994396⟩,
   ⟨1, 2, 1, 706057262541387834, 228237817507675206, 291585694560684216, -691156866868191570⟩,
   ⟨1, 4, 3, 43318088906797759956, 17944099155493766838, -17931418052501985108, 4624659967893718830⟩,
   ⟨1, 8, 7, 302639117524513308, 69887554030250495, -133600169313050286, 53762238442478412⟩,
   ⟨5, 2, 2, 3265703611158562266, 922012321453590444, 4859722086576546897, -8163455535043328663⟩,
   ⟨6, 2, 2, 582122214746086476, 20941096621789344, 80643357663717618, -140446297054789110⟩,
   ⟨5, 3, 3, 733341095159199912, 189577331436679494, 208749990969170574, 11880045198899724⟩,
   ⟨5, 4, 4, 733341095159199912, 208749990969170574, 11880045198899724, 189577331436679494⟩,
   ⟨6, 4, 4, 1165754604729321222, 355998642570418848, -63427359960227340, 195327841849506828⟩,
   ⟨5, 7, 6, 1165754604729321222, 195327841849506828, 355998642570418848, -63427359960227340⟩,
   ⟨6, 7, 6, 4826980418739549026, -194107857148124304, 177395251190350116, -325996494525739884⟩,
   ⟨6, 8, 7, 4826922771322443792, 177395251190350116, -325996494525739884, -194107857148124304⟩]
def cert9_99 : List Row :=
  [⟨0, 2, 1, 498030384653048406852, -475884484226973789660, 155967708983636620224, 200887126447051127160⟩,
   ⟨0, 3, 2, 670844120456519564940, -1545915744075670052569, 170889376934538748332, 933549750714287657676⟩,
   ⟨0, 7, 6, 344554878139012776312, -87984211236926078844, 16940667419945967852, 50435553142716231105⟩,
   ⟨0, 8, 7, 7325810714325050105004, -717927965626221693644, -792822477342918567858, 625448179269736980696⟩,
   ⟨1, 2, 1, 3760585831160425552824, 1372919638949811025920, 2236594534158448410552, -4825455203659129051104⟩,
   ⟨1, 4, 3, 165210940927852949052, 80795827473917010210, -98047661715441467568, 28139805099798516432⟩,
   ⟨1, 8, 7, 203288009039351614224, 46944366560827924881, -89719288905635628624, 36121162375862445420⟩,
   ⟨5, 2, 2, 9334185662825670513636, 1093856056087907801304, 3676918735891842944958, -3581011027016287885944⟩,
   ⟨6, 2, 2, 203288009039351614224, 36121162375862445420, 46944366560827924881, -89719288905635628624⟩,
   ⟨5, 3, 3, 492604323579993087540, 127323154016577143856, 140223079292635100916, 7981357276063928988⟩,
   ⟨5, 4, 4, 498251212719975076824, 145521581295975014592, 0, 140762119232400202152⟩,
   ⟨6, 4, 4, 783024778455267910716, 239093702748175959684, -42619816916847304596, 131166304660317761604⟩,
   ⟨5, 7, 6, 783024778455267910716, 131166304660317761604, 239093702748175959684, -42619816916847304596⟩,
   ⟨6, 7, 6, 3242260772350776148896, -130383200086846713468, 119129982064073347752, -218935254924441372240⟩,
   ⟨6, 8, 7, 3242260772350776148896, 119129982064073347752, -218935254924441372240, -130383200086846713468⟩]
def cert9_100 : List Row :=
  [⟨2, 0, 0, 5491473049173331458, -5376604831059141540, 1775148345478951758, 2268558400465688814⟩,
   ⟨2, 1, 1, 46947664967079755466, 16428085748616791718, 18588694700275311889, -45943837942747090921⟩,
   ⟨6, 1, 1, 388152965936388603510, 62232511681007884062, -27286513738058904214, -47745179774377000374⟩,
   ⟨2, 7, 6, 5622751012732405650, -550209111975531540, 648667584644837184, -549749455240380720⟩,
   ⟨5, 3, 3, 397640627183851616124, 84297764851575033436, 116127097917584028664, 2355281110912801680⟩,
   ⟨5, 4, 4, 28196769070030266342, 12925297578998041650, -10203000550142751540, 22531545774969924924⟩,
   ⟨6, 4, 4, 9066866997870469746, 2768420584466358696, -493257642490344942, 1518951904484772366⟩,
   ⟨5, 7, 6, 9066866997870469746, 1518951904484772366, 2768420584466358696, -493257642490344942⟩,
   ⟨6, 7, 6, 37543567019607585468, -1509696580929353208, 1379245999493550492, -2534823031662711972⟩,
   ⟨6, 8, 7, 37543567019607585468, 1379245999493550492, -2534823031662711972, -1509696580929353208⟩]
def cert9_101 : List Row :=
  [⟨0, 1, 0, 112412204857126083840, 46424280866026479360, -110043665206737830400, 36341175531330216960⟩,
   ⟨0, 3, 2, 35447291697388381440, -25851928508182237440, 5040090769909332480, 20324494292084277120⟩,
   ⟨0, 7, 6, 283683099260098352640, -138098642455308849354, 35694751063846855680, 61529511624162527479⟩,
   ⟨0, 8, 7, 1012940383829486380800, -99382867602469359360, -108912422388641948160, 87989480445020340480⟩,
   ⟨2, 1, 1, 112412204857126083840, 36341175531330216960, 46429721503940776413, -110051616908304879939⟩,
   ⟨6, 1, 1, 1130840899392531048960, 174484720476063214476, -159047125026938213940, -22210740687436116480⟩,
   ⟨2, 7, 6, 116012991148654494720, -7757093609800335360, 13347655215300967680, -13748303713376592640⟩,
   ⟨5, 3, 3, 220158033089606653440, 138991360891227102720, 89320754747449559040, -54355207371276698880⟩,
   ⟨5, 4, 4, 118098720094518777600, 34492366422563266560, 0, 33366612942676312320⟩,
   ⟨6, 4, 4, 185594524843855680000, 56673245110142814720, -10105432495579733760, 31088085522824574720⟩,
   ⟨5, 7, 6, 185594524843855680000, 31088085522824574720, 56673245110142814720, -10105432495579733760⟩,
   ⟨6, 7, 6, 768492637823520072960, -30907169851548211200, 28237783099663795200, -51895764280148597760⟩,
   ⟨6, 8, 7, 768492637823520072960, 28237783099663795200, -51895764280148597760, -30907169851548211200⟩]
def cert9_102 : List Row :=
  [⟨1, 0, 0, 609046825542249684, 156076191156013813, -371085719886026911, 104134991750986476⟩,
   ⟨2, 0, 0, 2717762563108740, -2660623619733408, 879060667312800, 1122190341351156⟩,
   ⟨1, 4, 3, 680066723915872056, 281533329653517718, -364349288659425941, 197348978889385222⟩,
   ⟨1, 8, 7, 115523222696023800, 49979726790625338, -85446161963916348, 62668234972729512⟩,
   ⟨2, 7, 6, 2805668629840020, -187532942360064, 322322244681360, -332647719186304⟩,
   ⟨5, 3, 3, 5936589706585776, 1482682325534256, 1610082422246256, 253462492408524⟩,
   ⟨5, 4, 4, 2855482067654412, 833961033076752, 0, 807270712815588⟩,
   ⟨6, 4, 4, 4487604706631844, 1369869539895780, -244671885735396, 751079776042260⟩,
   ⟨5, 7, 6, 4487604706631844, 751079776042260, 1369869539895780, -244671885735396⟩,
   ⟨6, 7, 6, 18583490548568388, -747201567215880, 683365018756260, -1255591653145116⟩,
   ⟨6, 8, 7, 18583342506992592, 683365018756260, -1255591653145116, -747201567215880⟩]
def cert9_103 : List Row :=
  [⟨0, 3, 2, 324604361412240, -236723668444536, 46315500347844, 186053719346040⟩,
   ⟨0, 7, 6, 154223673400871928, -27222034294189644, 3435660064264428, 18820503525881113⟩,
   ⟨0, 8, 7, 5946593557481304, 1454593237420180, -3535812385529424, 966291763667412⟩,
   ⟨1, 4, 3, 3073844958982980, 4503044733038442, -7539572085321222, 847138211490480⟩,
   ⟨1, 8, 7, 440986900747848, 101867710166768, -194762616847344, 78380077511736⟩,
   ⟨2, 7, 6, 147176226478120896, -35227672396206942, 15183590129954505, -933311510276851⟩,
   ⟨5, 3, 3, 1068819238796400, 276309566177736, 304191807189816, 17417795002608⟩,
   ⟨5, 4, 4, 1075152982433712, 305207271522972, 19001230911936, 278288861064396⟩,
   ⟨6, 4, 4, 1698630871731612, 518575260304920, -92631000695688, 284319889013160⟩,
   ⟨5, 7, 6, 1698630871731612, 284319889013160, 518575260304920, -92631000695688⟩,
   ⟨6, 7, 6, 7033622309234976, -283039168792380, 258439360915320, -475030772798400⟩,
   ⟨6, 8, 7, 72107874720053844, 258439360915320, -475030772798400, -283039168792380⟩]
def cert9_104 : List Row :=
  [⟨3, 0, 0, 204116385592921032, -313725423202484832, 29959803613280772, 206618571704008044⟩,
   ⟨6, 1, 1, 95668400027768063496, 10157878443525052023, 757533793291968203, -24842315539469880438⟩,
   ⟨5, 2, 2, 169528644836125344, 24113988274104036, 97253109733576608, -123736424679240912⟩,
   ⟨6, 2, 2, 81379471054137214728, 6319569957289183980, 12218819494407035587, -16824256546150646208⟩,
   ⟨3, 4, 3, 47452663042029912744, 3101205037433258448, 11461208123734255656, 12325781422664175312⟩,
   ⟨3, 7, 6, 8122029686868677580, -7113307870455904428, 7668491846804215812, 5040522421582776816⟩,
   ⟨3, 8, 7, 888320355915731508, -48471552187340436, 148595467849514532, 271099686354321132⟩,
   ⟨5, 4, 4, 558762516169643016, 159076072843793028, 9012298647897468, 144440354005491852⟩,
   ⟨6, 4, 4, 888320355915731508, 271099686354321132, -48471552187340436, 148595467849514532⟩,
   ⟨5, 7, 6, 888320355915731508, 148595467849514532, 271099686354321132, -48471552187340436⟩,
   ⟨6, 7, 6, 3677748575259564036, -147850412953344948, 135219276238338072, -248447151915011280⟩,
   ⟨6, 8, 7, 3677748575259564036, 135219276238338072, -248447151915011280, -147850412953344948⟩]
def cert9_105 : List Row :=
  [⟨0, 1, 0, 3711506215750391517228, 1532891020819318485755, -3633320793892144761377, 1199727892440036595944⟩,
   ⟨0, 2, 1, 3711506215750391517228, -3633382891762807399524, 1199727892440036595944, 1532933508836087659224⟩,
   ⟨0, 7, 6, 10560803805369368072508, -3252815330097148668468, 378460501060184470620, 1579894747572048980212⟩,
   ⟨0, 8, 7, 34815687704887449972360, -3222797338606908779188, -3180689024755914368928, 5410872072444382872300⟩,
   ⟨6, 1, 1, 28512986475804269485956, 4368422879903251328544, -3713011114306496473472, -1016899864518885382728⟩,
   ⟨5, 2, 2, 1170391125548433431412, 166457787832466574444, 671113537533100719918, -853683708387148439724⟩,
   ⟨6, 2, 2, 1590830757133066629180, 282670284303623861568, 367371419283938523069, -702137426378038169904⟩,
   ⟨3, 4, 3, 3854948418507677708448, 62401410239045405220, 996477584804288704656, 1097362800951343930080⟩,
   ⟨3, 7, 6, 1168446146527995652548, -243770703894868284288, 751896472984238012508, 253967749701293885796⟩,
   ⟨3, 8, 7, 6127818485474258792604, -333563902005079075176, 1026434075403384298728, 1871069817661143267168⟩,
   ⟨5, 4, 4, 3854948418507677708448, 1097362800951343930080, 62401410239045405220, 996477584804288704656⟩,
   ⟨6, 4, 4, 6127818485474258792604, 1871069817661143267168, -333563902005079075176, 1026434075403384298728⟩,
   ⟨5, 7, 6, 6127818485474258792604, 1026434075403384298728, 1871069817661143267168, -333563902005079075176⟩,
   ⟨6, 7, 6, 25372362627817687199424, -1020465659389687977312, 932270122617693933348, -1713364435420646697612⟩,
   ⟨6, 8, 7, 25372899647950971207168, 932270122617693933348, -1713364435420646697612, -1020465659389687977312⟩]
def cert9_106 : List Row :=
  [⟨1, 0, 0, 69066843847002108954, 41362336079313032961, -89175235043131714953, 25360568850563546598⟩,
   ⟨3, 0, 0, 35798692611686644332, -14032109649577142970, 4270748782624493400, 14236944936016499550⟩,
   ⟨1, 2, 1, 5824908626968073412, 1883056589672132952, 2405622620388182580, -5702185960800702912⟩,
   ⟨1, 4, 3, 170092058253684439950, 66908043718475152725, -65046449303359051374, 19880090137784682036⟩,
   ⟨1, 8, 7, 2496669920508985452, 576632900765084856, -1102049542182987090, 443765160861211728⟩,
   ⟨5, 2, 2, 43821318744379988658, 16356967837451809722, 17546865126341407065, -24815015146435457493⟩,
   ⟨6, 2, 2, 2496669920508985452, 443765160861211728, 576632900765084856, -1102049542182987090⟩,
   ⟨3, 4, 3, 6118952135105093130, 0, 1728916920965915604, 1787119479337814622⟩,
   ⟨3, 7, 6, 34595047900005824616, 8392757693854133754, 14927985112598947620, -1941514430213044302⟩,
   ⟨3, 8, 7, 15656466858968458908, -781497938153815344, 2741248975200192072, 4860308470892541282⟩,
   ⟨5, 4, 4, 6049736551386696168, 1722001765515788988, 98178132933896400, 1563977657636969652⟩,
   ⟨6, 4, 4, 9616548120875152380, 2936507956052841324, -523289448537667812, 1611103161445239924⟩,
   ⟨5, 7, 6, 9616548120875152380, 1611103161445239924, 2936507956052841324, -523289448537667812⟩,
   ⟨6, 7, 6, 39819390678601065686, -1601285348151850284, 1463274944141915916, -2689099061059422396⟩,
   ⟨6, 8, 7, 39819578045994371394, 1463274944141915916, -2689099061059422396, -1601285348151850284⟩]
def cert9_107 : List Row :=
  [⟨0, 2, 1, 9985797928302996800, -7086270796544185400, 2066564975400464000, 3017733827471886600⟩,
   ⟨0, 7, 6, 24927940015768097000, -3869204258777496100, -935559309028582700, 2332379332348347975⟩,
   ⟨0, 8, 7, 53474905416221014880, -6994577841182166620, -3160772138083021000, 4552535413379253300⟩,
   ⟨1, 2, 1, 4510862935691343000, 1458049321677001900, 1863063734712133800, -4415820442718916000⟩,
   ⟨1, 4, 3, 1422469311487324100, 815604162595201350, -1037425365599030100, 202269920941319000⟩,
   ⟨1, 8, 7, 1933261786539136900, 446516942945459925, -853432847152408600, 343615166900313000⟩,
   ⟨5, 2, 2, 28992590631888891700, 3454916468897686100, 11523140878543411558, -11348789826641007048⟩,
   ⟨6, 2, 2, 1933261786539136900, 343615166900313000, 446516942945459925, -853432847152408600⟩,
   ⟨3, 4, 3, 4685107506140792500, 75790295678012300, 1210938839948691700, 1333710006734813400⟩,
   ⟨3, 7, 6, 1420032324488031100, -296337619114028800, 913626426034945700, 308681488045230300⟩,
   ⟨3, 8, 7, 29157963924711614300, -3671277630194121183, 4143676219717176423, 10459305015675318078⟩,
   ⟨5, 4, 4, 4685107506140792500, 1333710006734813400, 75790295678012300, 1210938839948691700⟩,
   ⟨6, 4, 4, 7447432269839408000, 2274196267740227600, -405514636682355200, 1247507980155729600⟩,
   ⟨5, 7, 6, 7447432269839408000, 1247507980155729600, 2274196267740227600, -405514636682355200⟩,
   ⟨6, 7, 6, 30836884150102194780, -1240182683940207700, 1133094512371275300, -2082405390895868500⟩,
   ⟨6, 8, 7, 30836902392953834100, 1133094512371275300, -2082405390895868500, -1240182683940207700⟩]
def cert9_108 : List Row :=
  [⟨2, 0, 0, 35292010012943519472, -21598249933397327411, 6062245289680114080, 9091489244476861469⟩,
   ⟨3, 0, 0, 12918874682713140960, -26124666048453528283, 150640368848642400, 17131147411100859318⟩,
   ⟨2, 1, 1, 781921051253924400, 252729021694269120, 322955610912916800, -765448147610044080⟩,
   ⟨6, 1, 1, 9335619339142981248, 794600852085069120, -1221199929918657312, -551733897703912560⟩,
   ⟨2, 7, 6, 800453067853289760, -78246292308431520, 92334959898592320, -78318541885816960⟩,
   ⟨3, 4, 3, 821369320506374640, 0, 232029517773340560, 239893727207447040⟩,
   ⟨3, 7, 6, 24171062735271549552, 5910521177170690080, 10178847739129283116, -1404696395203863272⟩,
   ⟨3, 8, 7, 10168441646015518320, -1778965219172996400, 1214449521234571440, 3944176679048555040⟩,
   ⟨5, 4, 4, 812049125023652880, 231176658631595040, 13113298295457360, 209921147093395920⟩,
   ⟨6, 4, 4, 1290847074356963760, 394157569426267920, -70226589218647680, 216264234990323520⟩,
   ⟨5, 7, 6, 1290847074356963760, 216264234990323520, 394157569426267920, -70226589218647680⟩,
   ⟨6, 7, 6, 5345132109340929360, -215014742299069440, 196420797490516560, -360995013406350960⟩,
   ⟨6, 8, 7, 5345132109340929360, 196420797490516560, -360995013406350960, -215014742299069440⟩]
def cert9_109 : List Row :=
  [⟨0, 1, 0, 24763786325250092820, 10227622998045176010, -24242004534561515730, 8004786305099272290⟩,
   ⟨0, 7, 6, 106289718723460420260, -35394768055626468024, 4638561232125665880, 16689338416278473809⟩,
   ⟨0, 8, 7, 230339753425795818840, -3538858471651229878, -51904779458856616248, 24075214674902964090⟩,
   ⟨2, 1, 1, 24763786325250092820, 8004786305099272290, 10227819486153183812, -24242291709488604056⟩,
   ⟨6, 1, 1, 180163277673964454730, 27489898963858446990, -25164570066769391170, -3910546033886312100⟩,
   ⟨2, 7, 6, 25557165117139419540, -1708469102988947880, 2940234755737575870, -3028996154667834690⟩,
   ⟨3, 4, 3, 26015837231200436550, 0, 7350023410088336460, 7598297269926726930⟩,
   ⟨3, 7, 6, 8712516250136910330, -3292972769745188460, 5316990255871936740, 2702397511676879730⟩,
   ⟨3, 8, 7, 40886054786569280400, -2225743059632699250, 6848659455955734690, 12484446387144831540⟩,
   ⟨5, 4, 4, 39111095131419153150, 14633556268015493550, -6974746225856595270, 20902826465856863640⟩,
   ⟨6, 4, 4, 40886054786569280400, 12484446387144831540, -2225743059632699250, 6848659455955734690⟩,
   ⟨5, 7, 6, 40886054786569280400, 6848659455955734690, 12484446387144831540, -2225743059632699250⟩,
   ⟨6, 7, 6, 169292834511941121030, -6809083324709250060, 6220167005567375640, -11431867137678025920⟩,
   ⟨6, 8, 7, 169292834511941121030, 6220167005567375640, -11431867137678025920, -6809083324709250060⟩]
def cert9_110 : List Row :=
  [⟨1, 0, 0, 1786606507456831880820, 1066155448531468131252, -2299439366398424633760, 654095977802066155356⟩,
   ⟨2, 0, 0, 429801705317901744828, -519178449207399829848, 150244078821609528756, 237715220448367457796⟩,
   ⟨3, 0, 0, 65931173112819550536, -39126589676271305208, 11224841300569636740, 32244373239763469148⟩,
   ⟨1, 4, 3, 4115822955275056789764, 1620640614659132202318, -1577554387896598871760, 481959238579195244868⟩,
   ⟨1, 8, 7, 81105808194341510580, 18731981403469405071, -35801335937606315076, 14415059354415744024⟩,
   ⟨2, 7, 6, 193742448793892166168, -18955634256450679788, 22348405837525111344, -18945185066553980520⟩,
   ⟨3, 4, 3, 196561318714486345620, 3190218053846107284, 50807176413104671560, 55949540780093324364⟩,
   ⟨3, 7, 6, 4108171894502375051352, -513299175228218374645, 1667780477704757664938, 613766179472988228331⟩,
   ⟨3, 8, 7, 2492943194006109588744, -97597041202847578392, 405720672495016702824, 696767254204833135324⟩,
   ⟨5, 4, 4, 196561318714486345620, 55949540780093324364, 3190218053846107284, 50807176413104671560⟩,
   ⟨6, 4, 4, 312438815749690189560, 95402711324540732112, -17014496287179238848, 52330299505105894272⟩,
   ⟨5, 7, 6, 312438815749690189560, 52330299505105894272, 95402711324540732112, -17014496287179238848⟩,
   ⟨6, 7, 6, 1293692498946704764908, -52022497576474617192, 47530149704732139588, -87351208617214842300⟩,
   ⟨6, 8, 7, 1293692498946704764908, 47530149704732139588, -87351208617214842300, -52022497576474617192⟩]
def cert9_111 : List Row :=
  [⟨0, 7, 6, 3381415083665904516, -1073367887010303594, 629034285179312628, 722776856965256237⟩,
   ⟨0, 8, 7, 924627591279322392, 9930366570674968, -228599944794930324, 141329767194487872⟩,
   ⟨1, 4, 3, 67100646047382948, 38480002748324382, -48945683544244872, 9536421538089600⟩,
   ⟨1, 8, 7, 91215872011827024, 21060590940524751, -40255619417660724, 16199996087829708⟩,
   ⟨2, 7, 6, 217871470564579524, -21313902137630256, 25128470752866096, -21307090407960192⟩,
   ⟨3, 4, 3, 221030410199071704, 3576158076783600, 57135085540079316, 62920169084000844⟩,
   ⟨3, 7, 6, 146050295855842224, 136525794844675236, 266519140935759096, -47641163271887724⟩,
   ⟨3, 8, 7, 3037970253054951060, -528935865401248334, 350577868395769398, 1157821811978900398⟩,
   ⟨5, 4, 4, 221030410199071704, 62920169084000844, 3576158076783600, 57135085540079316⟩,
   ⟨6, 4, 4, 351345610517066088, 107284742303508000, -19120525183869648, 58859354699061840⟩,
   ⟨5, 7, 6, 351345610517066088, 58859354699061840, 107284742303508000, -19120525183869648⟩,
   ⟨6, 7, 6, 1454793026162491092, -58505946136179696, 53453345653409724, -98237062369245492⟩,
   ⟨6, 8, 7, 1454787501447786044, 53453345653409724, -98237062369245492, -58505946136179696⟩]
def cert9_112 : List Row :=
  [⟨4, 1, 1, 15288984855321408, 8766384991480536, -11148218123671860, 2170383993512196⟩,
   ⟨6, 1, 1, 3329100198062995818, 535829098262172309, -163034215506336223, -515252626807718646⟩,
   ⟨5, 2, 2, 18400115494485648, 2688905766706236, 18626379540970320, -28274251546880724⟩,
   ⟨6, 2, 2, 20777908197275460, 3688912043580456, 4796943689870101, -9170427931631736⟩,
   ⟨4, 3, 3, 50345878044725976, 814819929304920, 13014896507170404, 14331670028445756⟩,
   ⟨5, 3, 3, 2382538169073961908, 529714436041128492, 669687114140283456, 62104093520840448⟩,
   ⟨4, 8, 7, 15259355039710320, 3317895222015528, -3185205178191960, 9822283875075672⟩,
   ⟨5, 7, 6, 80037539419451460, 13406620098852288, 24437190425244828, -4355582894829936⟩,
   ⟨6, 7, 6, 1025643474831713892, -45207691168617516, 51136828913936304, -89674636946957832⟩,
   ⟨6, 8, 7, 469861274527248714, 17135557292512428, -31815014512405740, -19563085757220852⟩]
def cert9_113 : List Row :=
  [⟨0, 1, 0, 8005422924736699014, 2265573298402507881, -5307371241942888021, 1495375879239432960⟩,
   ⟨0, 2, 1, 2855900897940309912, -2795744027182624102, 923200400770708368, 1179492981378173842⟩,
   ⟨0, 3, 2, 2886852265570671552, -1659236060811935760, 894312457649037504, 1235936108927467584⟩,
   ⟨0, 7, 6, 1224096245302733880, -540253087540155528, 217509218798462976, 282679042864613318⟩,
   ⟨0, 8, 7, 21740427892237932486, -2829464623486210672, -1294009922773668408, 1885363111381989624⟩,
   ⟨4, 1, 1, 1083904756624037040, 1097134949062113192, -1665547712250284016, 158640931344637896⟩,
   ⟨6, 1, 1, 29015649438882974868, 3441549324671662512, -3929746038789058752, -1166441736971668080⟩,
   ⟨5, 2, 2, 900502731175109832, 128053697451104040, 516336121643966988, -656775883325046408⟩,
   ⟨6, 2, 2, 1224096245302733880, 217509218798462976, 282679042864613318, -540253087540155528⟩,
   ⟨4, 3, 3, 2966233420199128464, 48065653261267488, 766744271847037176, 844352253496158792⟩,
   ⟨5, 3, 3, 2966233420199128464, 766744271847037176, 844352253496158792, 48065653261267488⟩,
   ⟨4, 8, 7, 2745446997769215432, 1208253789100458408, -1537129881062352192, 2530850848865374728⟩,
   ⟨5, 7, 6, 4715046380270699088, 789806075179463496, 1439784795417057936, -256714284463587720⟩,
   ⟨6, 7, 6, 19522506834182491146, -785193714512978232, 717378140954241888, -1318406883141129936⟩,
   ⟨6, 8, 7, 19523515811670742872, 717378140954241888, -1318406883141129936, -785193714512978232⟩]
def cert9_114 : List Row :=
  [⟨1, 0, 0, 10536578388774480, 4353832887881400, -10314669171538200, 3402607997622960⟩,
   ⟨1, 2, 1, 3448453128673100499, 589399099839457320, 883319087552335537, -2100331153095458734⟩,
   ⟨1, 8, 7, 4512154083804360, 1044480111991750, -1997182955126520, 805448269968720⟩,
   ⟨5, 2, 2, 3718247523055722384, 1125373141398852478, 1550192723833507000, -2042998953354113492⟩,
   ⟨6, 2, 2, 657862202786798520, 357347809489489560, 284902668921741780, -487115388413327520⟩,
   ⟨4, 3, 3, 203238102665706633, 12862515739806600, 49239189646761240, 53003362614587217⟩,
   ⟨5, 3, 3, 11070804282121080, 3131385621000840, 3233228015384640, 0⟩,
   ⟨4, 8, 7, 3476577736701720, -581037660589680, 1931432075945400, 4134086528512920⟩,
   ⟨5, 7, 6, 17399326403303880, 2913827564886840, 5309383493875440, -945168888228600⟩,
   ⟨6, 7, 6, 72030088142916960, -2893038683969280, 2648821132725120, -4865565059402880⟩,
   ⟨6, 8, 7, 72030088142916960, 2648821132725120, -4865565059402880, -2893038683969280⟩]
def cert9_115 : List Row :=
  [⟨0, 2, 1, 32679676462295390220, -31991773225003168500, 10564228286987690700, 13496980843099658520⟩,
   ⟨0, 3, 2, 116181167224144911042, -91523535977405511166, 40968696837120919020, 61429031506937424411⟩,
   ⟨0, 7, 6, 14005880818906228560, -6182583753800278440, 2488842457905087900, 3234605051336018745⟩,
   ⟨0, 8, 7, 448828068325319711952, -47964626712608258048, -42705545694010907400, 38035494524070545040⟩,
   ⟨1, 2, 1, 252268216995076737840, 92060380388421332238, 149952345797886150951, -323545180908920737905⟩,
   ⟨1, 8, 7, 14005880818906228560, 3234605051336018745, -6182583753800278440, 2488842457905087900⟩,
   ⟨5, 2, 2, 664943291757592234002, 77906109796072824420, 261898036910968380615, -255024102635160483240⟩,
   ⟨6, 2, 2, 14005880818906228560, 2488842457905087900, 3234605051336018745, -6182583753800278440⟩,
   ⟨4, 3, 3, 33942256627636082880, 549040782559319820, 8773970793661970820, 9662318965612120500⟩,
   ⟨5, 3, 3, 33942256627636082880, 8773970793661970820, 9662318965612120500, 549040782559319820⟩,
   ⟨4, 8, 7, 10769317450900899660, -1805304796112830320, 5996721699003932820, 12833027162777564820⟩,
   ⟨5, 7, 6, 53953404527375961300, 9037872291344408820, 16475496167694453120, -2937475003965232500⟩,
   ⟨6, 7, 6, 223404053519750005980, -8985468993947467560, 8209060016276033640, -15086871620365434120⟩,
   ⟨6, 8, 7, 223404053519750005980, 8209060016276033640, -15086871620365434120, -8985468993947467560⟩]
def cert9_116 : List Row :=
  [⟨2, 0, 0, 11307186906242458, -11068419443954026, 3655574063832614, 4669230373640448⟩,
   ⟨2, 1, 1, 11307186906242458, 3655574063832614, 4669230373640448, -11068419443954026⟩,
   ⟨4, 1, 1, 4941159983468940, 5338804279881114, -8275061216162972, 819105044239482⟩,
   ⟨6, 1, 1, 461703716250645176, 74087553819248046, -23242727857846630, -70591415063682946⟩,
   ⟨2, 7, 6, 11668654314429112, -780415872109412, 1343066975372430, -1382545722443930⟩,
   ⟨4, 3, 3, 24307488563829558, -3061971622865540, 10776592545601498, 8526934211982256⟩,
   ⟨5, 3, 3, 403269577072536448, 85778824696470107, 117726087929250427, 2450682703210434⟩,
   ⟨4, 8, 7, 3559403835966440, 773783442601400, -742832104897344, 2290398990100144⟩,
   ⟨5, 7, 6, 18668078255217776, 3127580655939894, 5700573162136314, -1015867119643838⟩,
   ⟨6, 7, 6, 77297649701125854, -3108398629421624, 2840258979311996, -5219722022805444⟩,
   ⟨6, 8, 7, 77288171736145502, 2840258979311996, -5219722022805444, -3108398629421624⟩]
def cert9_117 : List Row :=
  [⟨0, 1, 0, 19602519263137770960, 8096020054196251684, -19189828841223055756, 6336739553586097656⟩,
   ⟨0, 3, 2, 6828596177634735504, -4052037633775082952, 1163077495116633096, 3339218751479164008⟩,
   ⟨0, 7, 6, 10229342301121751808, -5239827536258827512, 2979040849383727128, 2967016801713170206⟩,
   ⟨0, 8, 7, 175878925760213239746, -22939059646293579776, -10437404827664206392, 15134356576277778840⟩,
   ⟨2, 1, 1, 19602519263137770960, 6336739553586097656, 8095851783944132208, -19189582907777650368⟩,
   ⟨4, 1, 1, 10685326075766518176, 12498535554725840256, -19824930929441774136, 2044752416020674360⟩,
   ⟨6, 1, 1, 175419011607300565650, 15096889378011513072, -22732829803001114472, -10628726691151520952⟩,
   ⟨2, 7, 6, 20229915637476528165, -1352805009741553368, 2327749339095660480, -2397221224668860148⟩,
   ⟨4, 3, 3, 20359834972775057760, 330030214515617616, 5262945594763544688, 5795458114803236880⟩,
   ⟨5, 3, 3, 20359834972775057760, 5262945594763544688, 5795458114803236880, 330030214515617616⟩,
   ⟨4, 8, 7, 17591248173227376648, -6344668173225961568, 17889391410495108504, 34521736089505958920⟩,
   ⟨5, 7, 6, 32363687557741652112, 5421442628730976848, 9882571423550994168, -1761755492945688240⟩,
   ⟨6, 7, 6, 134004260106710182371, -5389696329323890584, 4924032579443158896, -9049524142949978688⟩,
   ⟨6, 8, 7, 134008210581964694976, 4924032579443158896, -9049524142949978688, -5389696329323890584⟩]
def cert9_118 : List Row :=
  [⟨1, 0, 0, 19580523065904528, 8086827749746284, -19168112781549396, 6329601320754852⟩,
   ⟨2, 0, 0, 484445578690019772, -474976517556244475, 171084521440308672, 191433415381971281⟩,
   ⟨1, 8, 7, 8391652742530512, 1937033328329841, -3705715598553360, 1488263200064172⟩,
   ⟨2, 7, 6, 2175731124746782680, -178382213626887024, 347548307459162544, -212753903376899984⟩,
   ⟨4, 3, 3, 2681161046486767404, 15689521687423500, 567525256385412044, 783144687337951208⟩,
   ⟨5, 3, 3, 301196977674031404, 253411177334621544, 141774805787150340, -117154405560071628⟩,
   ⟨4, 8, 7, 6455117494254240, -1081310140643796, 3592153346339628, 7686371386676808⟩,
   ⟨5, 7, 6, 32323403156413824, 5415126342402168, 9867962021309028, -1757226428991432⟩,
   ⟨6, 7, 6, 133848056635490232, -5385241539188028, 4916477054486232, -9037164491955936⟩,
   ⟨6, 8, 7, 133848056635490232, 4916477054486232, -9037164491955936, -5385241539188028⟩]
def cert9_119 : List Row :=
  [⟨0, 3, 2, 13398386120598607128, -9770598926567519040, 1904362105594872924, 7682010039865649124⟩,
   ⟨0, 7, 6, 18211310777018903544, -8038126987273370988, 3234249181711007460, 4204900888343390235⟩,
   ⟨0, 8, 7, 510218226885824973516, -66745217451158848888, -30153153909490315704, 43415837267219929512⟩,
   ⟨1, 8, 7, 18211310777018903544, 4204900888343390235, -8038126987273370988, 3234249181711007460⟩,
   ⟨2, 7, 6, 1513280790791254232748, -387460218253879784520, 245707945876028271636, 28564743893782924308⟩,
   ⟨4, 3, 3, 1618371664616146427988, 9802262904570284148, 344062264912982972980, 472474444893269504920⟩,
   ⟨5, 3, 3, 44135061910425594108, 11408078931853371768, 12563519122948061268, 714701217776698152⟩,
   ⟨4, 8, 7, 136503409169920380588, 51413097668297716528, -55231024487680281240, 163997259430541721718⟩,
   ⟨5, 7, 6, 70153804977840579996, 11753455767547397904, 21422942831585078784, -3817771062047678736⟩,
   ⟨6, 7, 6, 290476287346509167904, -11684007883020324852, 10671406790564550888, -19613572659998501184⟩,
   ⟨6, 8, 7, 290476287346509167904, 10671406790564550888, -19613572659998501184, -11684007883020324852⟩]
def cert9_120 : List Row :=
  [⟨3, 0, 0, 141270688923980, -217129869150040, 20668219762190, 143025732560130⟩,
   ⟨4, 1, 1, 117422743044530, 67362704269875, -85625481871930, 16580000468570⟩,
   ⟨6, 1, 1, 56881185176643933, 6787806767173740, 3927553334815222, -19718880492987621⟩,
   ⟨5, 2, 2, 117422743044530, 16580000468570, 67362704269875, -85625481871930⟩,
   ⟨6, 2, 2, 90019243938817620, 663200018742800, 10302715247580105, -15148669469214820⟩,
   ⟨3, 7, 6, 14559511644345360, -12857275921620715, 13817726965847420, 9101719676396065⟩,
   ⟨3, 8, 7, 59474813439233031, -2209001158319340, 9641578700588136, 16420154607065701⟩,
   ⟨4, 8, 7, 117195619750440, 25516808344720, -24529315761720, 75404933637880⟩,
   ⟨5, 7, 6, 614595633807540, 102967013385390, 187603840918340, -33387124231230⟩,
   ⟨6, 7, 6, 2544462263690270, -102432605634590, 93542350980210, -171932333626130⟩,
   ⟨6, 8, 7, 2544462263690270, 93542350980210, -171932333626130, -102432605634590⟩]
def cert9_121 : List Row :=
  [⟨0, 1, 0, 51587849357002358400, 21306064590511614810, -50501474902953554790, 16676341430139431040⟩,
   ⟨0, 2, 1, 51587849357002358400, -50501229761887391068, 16676341430139431040, 21305896862413713316⟩,
   ⟨0, 7, 6, 52496520899528465760, -30968143525751752320, 16726501642678027200, 16505443013701842200⟩,
   ⟨0, 8, 7, 427294656030238919496, -55674724278189512224, -25392642978192409920, 36902482516856436480⟩,
   ⟨4, 1, 1, 16267342774055493120, 9327694907876567040, -11864819504321784000, 2313157493606799840⟩,
   ⟨6, 1, 1, 383252513544139646463, 57248236418088555840, -53371299333917282252, -8997970433846634240⟩,
   ⟨5, 2, 2, 16267342774055493120, 2313157493606799840, 9327694907876567040, -11864819504321784000⟩,
   ⟨6, 2, 2, 22111007534801945760, 3927930489560837760, 5105891634657934120, -9760019816644537440⟩,
   ⟨3, 7, 6, 16450620473715748320, -3771662135113672800, 10520139960498648480, 3761848180486556160⟩,
   ⟨3, 8, 7, 85172834571927777591, -4635961181932560480, 14268083805068052960, 26008070201262108960⟩,
   ⟨4, 8, 7, 16240333428842402880, 3530758907001886560, -3389672824242825120, 10450687358522130720⟩,
   ⟨5, 7, 6, 85172040890536279680, 14268083805068052960, 26008070201262108960, -4635961181932560480⟩,
   ⟨6, 7, 6, 352676514544208129786, -14183764714759960320, 12957871168761742080, -23814525522170423040⟩,
   ⟨6, 8, 7, 352670666642038224480, 12957871168761742080, -23814525522170423040, -14183764714759960320⟩]
def cert9_122 : List Row :=
  [⟨1, 0, 0, 231766488335454168096, 135839067971728098549, -293526005125376717067, 83594107235967440112⟩,
   ⟨3, 0, 0, 17296852408647375564, -10263512714268373560, 2946824509372760016, 8457809933612512746⟩,
   ⟨1, 2, 1, 1605785463716720346522, 279211622263069011516, 506307512890450134163, -1121243667368623156447⟩,
   ⟨1, 8, 7, 21276324823014008748, 4911898901751853011, -9388280648450395692, 3777980140221487200⟩,
   ⟨5, 2, 2, 385108405593477297732, 110612961872118109404, 579711876405669419958, -976085245661190468804⟩,
   ⟨6, 2, 2, 21276324823014008748, 3777980140221487200, 4911898901751853011, -9388280648450395692⟩,
   ⟨3, 7, 6, 1732317585539579035074, 63797491301206847184, 713225980771713461052, 101278354789883345382⟩,
   ⟨3, 8, 7, 1505471134969317807522, -65220530487356940696, 280136038005942826152, 478385050284281846252⟩,
   ⟨4, 8, 7, 15628244513382885384, 3397444459431062040, -3261656187724550616, 10055723806556191764⟩,
   ⟨5, 7, 6, 81963279142105164804, 13728513127187198340, 25029118428967352700, -4464313199028390708⟩,
   ⟨6, 7, 6, 339375955996096195176, -13651101573333640416, 12470932539054928224, -22919746184010355680⟩,
   ⟨6, 8, 7, 339375955996096195176, 12470932539054928224, -22919746184010355680, -13651101573333640416⟩]
def cert9_123 : List Row :=
  [⟨0, 2, 1, 704735528728817040, -478018873782357700, 136308034597491120, 203884916593259980⟩,
   ⟨0, 7, 6, 980254228265741520, -159760260280617360, -31620689831246880, 95139274972561820⟩,
   ⟨0, 8, 7, 2914876296614637810, -380893416280417560, -172526696386327920, 249073939032238320⟩,
   ⟨1, 2, 1, 273386679020276640, 88376103464179440, 112903127061532080, -267619948827656880⟩,
   ⟨1, 8, 7, 117171223936013520, 27059107782073640, -51720762774342480, 20819308780037040⟩,
   ⟨5, 2, 2, 1600492389651027600, 191188297655540640, 636931758570144960, -628295260127698020⟩,
   ⟨6, 2, 2, 117171223936013520, 20819308780037040, 27059107782073640, -51720762774342480⟩,
   ⟨3, 7, 6, 86064273988296240, -17955208929359520, 55381159444490880, 18706274302563120⟩,
   ⟨3, 8, 7, 1774209686974915821, -94489608078181680, 316464523754062320, 566436752082648720⟩,
   ⟨4, 8, 7, 86064273988296240, 18706274302563120, -17955208929359520, 55381159444490880⟩,
   ⟨5, 7, 6, 451359018172018320, 75608156358811440, 137823567253903440, -24569609929803120⟩,
   ⟨6, 7, 6, 1868923384130361992, -75160144960380480, 68668674574924320, -126200202389046240⟩,
   ⟨6, 8, 7, 1869090032710430233, 68668674574924320, -126200202389046240, -75160144960380480⟩]
def cert9_124 : List Row :=
  [⟨2, 0, 0, 567693305421046620816, -347819079667738719713, 97632999177627439680, 146439933690948813647⟩,
   ⟨3, 0, 0, 203404404721853097840, -419241901448240058089, 6908323965652309200, 272393556784678532394⟩,
   ⟨2, 1, 1, 15219220640598466800, 4920329603783637120, 6285213043151380800, -14898632592759872880⟩,
   ⟨4, 1, 1, 4798366759497215520, 2751450088440817680, -3500333631020299920, 682991928003960960⟩,
   ⟨6, 1, 1, 175548896369337946224, 14959614014903083680, -22955551911958875616, -10380780375121427040⟩,
   ⟨2, 7, 6, 15581624520763833840, -1524535553580270000, 1796338463704295280, -1523871810210003760⟩,
   ⟨3, 7, 6, 365103546952776530976, 89313390870946537680, 154012658877905699028, -21215009417987698296⟩,
   ⟨3, 8, 7, 156746647476909040320, -27326646425546233920, 18696596559753087360, 60645153158249666160⟩,
   ⟨4, 8, 7, 5016157552865825520, -840861845701416000, 2792949134159054640, 5976179370034658400⟩,
   ⟨5, 7, 6, 25127830575696747360, 4209562944013608720, 7673205231962867520, -1367726182354870800⟩,
   ⟨6, 7, 6, 104043017808052369200, -4185067885371209760, 3822166197678143040, -7025059830897884160⟩,
   ⟨6, 8, 7, 104043017808052369200, 3822166197678143040, -7025059830897884160, -4185067885371209760⟩]
def cert9_125 : List Row :=
  [⟨0, 1, 0, 4612911113216471921856, 1905252002949437421175, -4515935858169188946649, 1491205582245306115188⟩,
   ⟨0, 7, 6, 11663018388624512835744, -4801876339062184137756, 1034809570107471658500, 2203401576440519950313⟩,
   ⟨0, 8, 7, 37226340517752745824192, -3794552389281381923858, -3794601701863659116430, 3219067614002147053146⟩,
   ⟨2, 1, 1, 4612911113216471921856, 1491205582245306115188, 1905110466406004481624, -4515728997067248496536⟩,
   ⟨4, 1, 1, 1592886870438475069458, 1271965018700244076299, -1821444810270907940118, 229817708004737618766⟩,
   ⟨6, 1, 1, 32391210437966573202828, 4935231798444729615834, -4520066522874641796070, -711948984233940501048⟩,
   ⟨2, 7, 6, 4760663923139643092574, -318361413829585628502, 547819188070807604952, -564119045647158835548⟩,
   ⟨3, 7, 6, 1622941339692031202844, -613327133030654506464, 990537717195047653632, 503359543629592830180⟩,
   ⟨3, 8, 7, 7616018469109233585402, -414643695570019948032, 1275689948196734166096, 2325532046074565003676⟩,
   ⟨4, 8, 7, 3181454535714762431124, -1040033263780483026822, 2979351727500729270690, 5814676427421804235470⟩,
   ⟨5, 7, 6, 7616018469109233585402, 1275689948196734166096, 2325532046074565003676, -414643695570019948032⟩,
   ⟨6, 7, 6, 31534931751577120020336, -1268226615747365700426, 1158755332529536773174, -2129548111840297762614⟩,
   ⟨6, 8, 7, 31535236756659485874024, 1158755332529536773174, -2129548111840297762614, -1268226615747365700426⟩]
def cert9_126 : List Row :=
  [⟨1, 0, 0, 28506434494194903246, 11773547797408633236, -27907852668198577074, 9216520170135213936⟩,
   ⟨2, 0, 0, 1124566963781229553494, -702513217734286891673, 200114924156716989420, 295090830362310324485⟩,
   ⟨3, 0, 0, 336579280857317788290, -606732378531125462616, -33126994205824078560, 419486404559394869151⟩,
   ⟨1, 8, 7, 12217629051157890360, 2822080983293181610, -5391336309487458330, 2172934025877074460⟩,
   ⟨2, 7, 6, 29187013830601685058, -2853513362283856272, 3365997802349204022, -2855660916127939634⟩,
   ⟨3, 7, 6, 1275518909938485900324, -136370059563628774884, 516492269678948231270, 177448444505372018972⟩,
   ⟨3, 8, 7, 847044574309641856512, -149291879822411195311, 101446744084254405447, 330331070564041068522⟩,
   ⟨4, 8, 7, 9396914693038216344, -1574708710795576356, 5231441164187069832, 11196760046547717642⟩,
   ⟨5, 7, 6, 47066570975601537360, 7882613611075713510, 14370063699432350910, -2562422200326738750⟩,
   ⟨6, 7, 6, 194883482992529919588, -7838961995239559184, 7160725444844504676, -13160600420878130220⟩,
   ⟨6, 8, 7, 194883482992529919588, 7160725444844504676, -13160600420878130220, -7838961995239559184⟩]
def cert9_127 : List Row :=
  [⟨0, 7, 6, 888312015196514244, -317528576431479033, 198474859590797322, 209645288834454910⟩,
   ⟨0, 8, 7, 211628805486132006, 10124254603894851, -64264358680628295, 31884709419504753⟩,
   ⟨1, 8, 7, 27405348211395084, 6328381748496843, -12096454242330906, 4868464857181044⟩,
   ⟨2, 7, 6, 65459685090575559, -6403089649118547, 7548610791984675, -6402496729272343⟩,
   ⟨3, 7, 6, 31869145273541898, 25599907279703904, 51131332317171246, -8637694988185494⟩,
   ⟨3, 8, 7, 888258841651186047, -154623564482579283, 102553697866696443, 338563860914377398⟩,
   ⟨4, 8, 7, 20127553559164086, 4374878419559025, -4199206580778279, 12952482270287931⟩,
   ⟨5, 7, 6, 105562263578467752, 17682700889798910, 32233346289072705, -5746282689486066⟩,
   ⟨6, 7, 6, 437100362391627249, -17578146450448437, 16060419874127748, -29515846403958222⟩,
   ⟨6, 8, 7, 437102544656407035, 16060419874127748, -29515846403958222, -17578146450448437⟩]
def cert9_128 : List Row :=
  [⟨7, 0, 0, 85473004419936, -16917916451184, -2060456236272, 9083879678412⟩,
   ⟨7, 2, 2, 4585826314299888, -996553109289956, 746154037172887, -31466263870273⟩,
   ⟨7, 3, 3, 1825339817695968, -359300571894193, 730122205337280, 345934420130219⟩,
   ⟨7, 5, 5, 28846387307808, 4829652892512, 8805447502992, -1570751390880⟩,
   ⟨7, 6, 6, 119441783705328, -4804651313280, 4388864180400, -8066270377872⟩,
   ⟨7, 8, 7, 2594881297733760, -248030884334016, -118471613728608, 143315884887552⟩]
def cert9_129 : List Row :=
  [⟨0, 1, 0, 1443335289286324, 596092067800460, -1412845593542544, 466492344879834⟩,
   ⟨0, 2, 1, 63711418439906972, -41184073793971388, 10989189954421630, 17884803233087448⟩,
   ⟨0, 3, 2, 98109665553591972, -46932464122596925, 25213151538877868, 38728758405822728⟩,
   ⟨0, 8, 7, 1477812099088906, -144574766081770, -144474250601296, 170507760044062⟩,
   ⟨7, 2, 2, 47225317406481326, -19893071512785034, 7819903349916252, 6128630871554592⟩,
   ⟨7, 3, 3, 454296466582322, -94752592926824, 292466543019182, 98739706985626⟩,
   ⟨7, 5, 5, 2383121526558066, 399277051819338, 727765583791918, -129698474971618⟩,
   ⟨7, 6, 6, 9867169151050526, -396835116911352, 362559338069718, -666317120062146⟩,
   ⟨7, 8, 7, 9867169151050526, -666317120062146, -396835116911352, 362559338069718⟩]
def cert9_130 : List Row :=
  [⟨1, 0, 0, 272976980905824297564, 112742172570079380636, -267234855624799065696, 88247905282087943700⟩,
   ⟨7, 0, 0, 117006623188730227260, -51640654328014187436, 20785146955268887884, 27017805551758586796⟩,
   ⟨1, 2, 1, 272976980905824297564, 88247905282087943700, 112742172570079380636, -267234855624799065696⟩,
   ⟨1, 4, 3, 86074169413559128956, 49352810442251659770, -62778646079148556788, 12244096286005226412⟩,
   ⟨1, 6, 5, 2161791226137269082912, 207482621591277193071, -226212474078629601969, -204234988638676337496⟩,
   ⟨1, 8, 7, 347121366617408103252, 54369589428556193862, -106993972573073164656, 18265152275823978756⟩,
   ⟨7, 2, 2, 2091286396741721983500, -44609676806356826472, 319773886108136219661, -292463841958914822147⟩,
   ⟨7, 3, 3, 85929894909010756296, -17938130065514334060, 55295608443239628156, 18683339245529406756⟩,
   ⟨7, 5, 5, 450694315608509740152, 75492907515270244692, 137618640738541067952, -24536284073526577044⟩,
   ⟨7, 6, 6, 1866171479732593907412, -75051597266063457732, 68570236904590373568, -126018970572851906088⟩,
   ⟨7, 8, 7, 1866075883521228475972, -126018970572851906088, -75051597266063457732, 68570236904590373568⟩]
def cert9_131 : List Row :=
  [⟨0, 2, 1, 773638570040880319776, -757353558561329564604, 250076887041355247412, 319528160355796897428⟩,
   ⟨0, 3, 2, 483667713078720841440, -942637417972181923145, 98945087384572048620, 588110312817418677090⟩,
   ⟨0, 8, 7, 792048962207356570332, -77479289520160433400, -77461509630244068252, 91333926816528044880⟩,
   ⟨1, 2, 1, 773638570040880319776, 250076887041355247412, 319528160355796897428, -757353558561329564604⟩,
   ⟨1, 4, 3, 243959237226285916104, 139880859386559661188, -177928829128424917620, 34695403646027005728⟩,
   ⟨1, 6, 5, 5494562573864050813896, 606738743395960675500, 38666691068410945116, -1411182649350930694680⟩,
   ⟨1, 8, 7, 2264473568677777901136, 554357338025115581369, -1277336822575184653296, 366628168494647953740⟩,
   ⟨7, 2, 2, 5796871098519161150028, -124593262430848634808, 885565712432078367228, -810254769423065327460⟩,
   ⟨7, 3, 3, 243557138177408119680, -50836808322407119320, 156703743619804092096, 52949701461230819784⟩,
   ⟨7, 5, 5, 1277296350120954469152, 213965689265245916460, 390036077411462531280, -69534414095224653036⟩,
   ⟨7, 6, 6, 5288837511250290493188, -212710396856354308296, 194332829102031347244, -357150119485385609460⟩,
   ⟨7, 8, 7, 5288837511250290493188, -357150119485385609460, -212710396856354308296, 194332829102031347244⟩]
def cert9_132 : List Row :=
  [⟨2, 0, 0, 3674473589367504, -3596823230421540, 1188197001984468, 1517150756963100⟩,
   ⟨7, 0, 0, 1574983695602100, -694457927177112, 279834312427908, 363589259341322⟩,
   ⟨2, 1, 1, 612177726199467744, 104712241589188548, 156948276521597511, -373133990706160233⟩,
   ⟨2, 5, 4, 674166858729847536, 199186434238663182, 266296368512394606, -340098107294395759⟩,
   ⟨2, 6, 5, 97697337464032404, 52865243431079604, 42187586525453460, -72113741843005548⟩,
   ⟨7, 3, 3, 10116523179658140, 12107595591121632, 22902460585722816, -4412056449281628⟩,
   ⟨7, 5, 5, 15458281834695588, 1921006105333560, 5772498382020720, -2440858452905208⟩,
   ⟨7, 6, 6, 25117693467351072, -1009454666297532, 923432300996208, -1696587087913704⟩,
   ⟨7, 8, 7, 25116308342722360, -1696587087913704, -1009454666297532, 923432300996208⟩]
def cert9_133 : List Row :=
  [⟨0, 1, 0, 42530420185705452, 17561473036533888, -41627917900597644, 13747043735660004⟩,
   ⟨0, 3, 2, 13408605378744576, -9782480126079276, 1901701243620024, 7691780838987000⟩,
   ⟨0, 8, 7, 43884173613367164, -5202434515940332, -2933132426600376, 5044343129263284⟩,
   ⟨2, 1, 1, 6770678329527676740, 1158184405701296820, 1735979620359491855, -4127115691136429525⟩,
   ⟨2, 5, 4, 7356255077558192124, 2121863733296944359, 2905056437901455700, -3675406342701384971⟩,
   ⟨2, 6, 5, 1034267618733547968, 559309675083329940, 446406907818213727, -763033449834183528⟩,
   ⟨7, 3, 3, 148880644818320184, 180967824276349572, 341709927698943804, -66099183277232028⟩,
   ⟨7, 5, 5, 124932102038495136, 17029990598399856, 44270960306984796, -16116112234068000⟩,
   ⟨7, 6, 6, 290734664702586720, -11700297481933368, 10678075505943912, -19629424701094824⟩,
   ⟨7, 8, 7, 290744809804597016, -19629424701094824, -11700297481933368, 10678075505943912⟩]
def cert9_134 : List Row :=
  [⟨1, 0, 0, 173378492219296672, 44925707211214965, -106630661813119483, 29935972861514356⟩,
   ⟨2, 0, 0, 7265798693144992, -7113066252099808, 2348777269046208, 3000986071347264⟩,
   ⟨7, 0, 0, 3114503426178144, -1374591969406656, 553139110812288, 719115243254408⟩,
   ⟨1, 4, 3, 45222562228747904, 67792244452445150, -114048809370299639, 12908643204192736⟩,
   ⟨1, 6, 5, 216630010897144768, 18069898937170080, -24696958759133408, -18395315354351936⟩,
   ⟨1, 8, 7, 3114503426178144, 719115243254408, -1374591969406656, 553139110812288⟩,
   ⟨2, 5, 4, 4503543058926912, 660464609925120, 2011227316416864, -2251083545494784⟩,
   ⟨2, 6, 5, 3114503426178144, 553139110812288, 719115243254408, -1374591969406656⟩,
   ⟨7, 3, 3, 2287546695834400, -477460874258368, 1471597708989408, 497292759964000⟩,
   ⟨7, 5, 5, 130015375983317440, 21135595971217728, 36211348207082048, -5015403131618880⟩,
   ⟨7, 6, 6, 49671754554149728, -1997905445023488, 1824828335190432, -3353921847276000⟩,
   ⟨7, 8, 7, 49671754554149728, -3353921847276000, -1997905445023488, 1824828335190432⟩]
def cert9_135 : List Row :=
  [⟨0, 3, 2, 11027641461026190, -8044844066829570, 1567601550234720, 6324341986600365⟩,
   ⟨0, 8, 7, 3998320662016320486, -32069471682056122, -947391763482845188, 411267810796454150⟩,
   ⟨1, 4, 3, 11027641461026190, 6324341986600365, -8044844066829570, 1567601550234720⟩,
   ⟨1, 6, 5, 202198827736525620, 32854315823669340, 49466537807406720, -120237216127378350⟩,
   ⟨1, 8, 7, 4213344513675102960, 512877999539334275, -742531487083055670, 91225701326159400⟩,
   ⟨2, 5, 4, 83442124184368950, 22599589015883880, 120841739529419145, -201842030071037290⟩,
   ⟨2, 6, 5, 14990189824119510, 2667099859774350, 3463601110414445, -6618762100991040⟩,
   ⟨7, 3, 3, 11016755339149560, -2296971715968930, 7086865341686130, 2393526883918170⟩,
   ⟨7, 5, 5, 57761762677398780, 9672639467440950, 17635517440140600, -3146089222346070⟩,
   ⟨7, 6, 6, 2043603984268556864, -9623331738940920, 8789765835244680, -16155004864918920⟩,
   ⟨7, 8, 7, 239157211507684470, -16155004864918920, -9623331738940920, 8789765835244680⟩]
def cert9_136 : List Row :=
  [⟨3, 0, 0, 403051983348000, -861774356099544, 93183212269560, 527776658717184⟩,
   ⟨7, 0, 0, 1604182203275820, -261923632163760, -51434245636200, 155904853285195⟩,
   ⟨7, 2, 2, 26900137930716540, -4107937597916082, 4325715038236767, -1355278579088437⟩,
   ⟨3, 4, 3, 19927226151338100, 119953082805360, 4233188808390360, 5818172054665740⟩,
   ⟨3, 5, 4, 470969250392760, 121757793178560, 134058594461400, 7639940579880⟩,
   ⟨3, 8, 7, 748593862803360, -40726297421880, 125427370937400, 228596647272000⟩,
   ⟨7, 5, 5, 748593862803360, 125427370937400, 228596647272000, -40726297421880⟩,
   ⟨7, 6, 6, 3099770537008320, -124645329775680, 113920193843520, -209346403291200⟩,
   ⟨7, 8, 7, 6254163641312160, -515124497523720, -269503415731200, 290945093736600⟩]
def cert9_137 : List Row :=
  [⟨0, 1, 0, 5491473049173331458, 2268558400465688814, -5376604831059141540, 1775148345478951758⟩,
   ⟨0, 2, 1, 46947664967079755466, -45943837942747090921, 16428085748616791718, 18588694700275311889⟩,
   ⟨0, 8, 7, 5622751012732405650, -549749455240380720, -550209111975531540, 648667584644837184⟩,
   ⟨7, 2, 2, 388152965936388603510, -47745179774377000374, 62232511681007884062, -27286513738058904214⟩,
   ⟨3, 4, 3, 397640627183851616124, 2355281110912801680, 84297764851575033436, 116127097917584028664⟩,
   ⟨3, 5, 4, 28196769070030266342, 22531545774969924924, 12925297578998041650, -10203000550142751540⟩,
   ⟨3, 8, 7, 9066866997870469746, -493257642490344942, 1518951904484772366, 2768420584466358696⟩,
   ⟨7, 5, 5, 9066866997870469746, 1518951904484772366, 2768420584466358696, -493257642490344942⟩,
   ⟨7, 6, 6, 37543567019607585468, -1509696580929353208, 1379245999493550492, -2534823031662711972⟩,
   ⟨7, 8, 7, 37543567019607585468, -2534823031662711972, -1509696580929353208, 1379245999493550492⟩]
def cert9_138 : List Row :=
  [⟨1, 0, 0, 10741124547961980480, 4436155307940546960, -10515029265973496880, 3472275421568590560⟩,
   ⟨3, 0, 0, 3386861648372941200, -2470148050492362240, 481423085284569120, 1942031825704386360⟩,
   ⟨7, 0, 0, 4603665347801871120, -2032116989023764720, 818053838467422480, 1063180709848876080⟩,
   ⟨1, 2, 1, 10741124547961980480, 3472275421568590560, 4436155307940546960, -10515029265973496880⟩,
   ⟨1, 4, 3, 3386861648372941200, 1942031825704386360, -2470148050492362240, 481423085284569120⟩,
   ⟨1, 6, 5, 106314852448912572168, 9110641746746607402, -12844667784960625782, -7854869826981722160⟩,
   ⟨1, 8, 7, 9659064501435278160, 1407842793755562780, -2560129405142324400, 422958042669365280⟩,
   ⟨7, 2, 2, 103284043931959194678, -5139899410538193840, 15977679958819561242, -12442342104104964702⟩,
   ⟨3, 4, 3, 11156317702159014000, 180876225590786880, 2883514172107670640, 3175660653735477600⟩,
   ⟨3, 5, 4, 11156317702159014000, 2883514172107670640, 3175660653735477600, 180876225590786880⟩,
   ⟨3, 8, 7, 17734091754514877280, -965586719441725920, 2970593769127834080, 5415324572233255680⟩,
   ⟨7, 5, 5, 17733661184342592951, 2970593769127834080, 5415324572233255680, -965586719441725920⟩,
   ⟨7, 6, 6, 73430266492114297920, -2953398168358656480, 2698005113898937920, -4958566426801975680⟩,
   ⟨7, 8, 7, 73432553943950203211, -4958566426801975680, -2953398168358656480, 2698005113898937920⟩]
def cert9_139 : List Row :=
  [⟨0, 2, 1, 112412204857126083840, -110051616908304879939, 36341175531330216960, 46429721503940776413⟩,
   ⟨0, 8, 7, 116012991148654494720, -13748303713376592640, -7757093609800335360, 13347655215300967680⟩,
   ⟨1, 2, 1, 112412204857126083840, 36341175531330216960, 46424280866026479360, -110043665206737830400⟩,
   ⟨1, 4, 3, 35447291697388381440, 20324494292084277120, -25851928508182237440, 5040090769909332480⟩,
   ⟨1, 6, 5, 1012940383829486380800, 87989480445020340480, -99382867602469359360, -108912422388641948160⟩,
   ⟨1, 8, 7, 283683099260098352640, 61529511624162527479, -138098642455308849354, 35694751063846855680⟩,
   ⟨7, 2, 2, 1130840899392531048960, -22210740687436116480, 174484720476063214476, -159047125026938213940⟩,
   ⟨3, 4, 3, 220158033089606653440, -54355207371276698880, 138991360891227102720, 89320754747449559040⟩,
   ⟨3, 5, 4, 118098720094518777600, 33366612942676312320, 34492366422563266560, 0⟩,
   ⟨3, 8, 7, 185594524843855680000, -10105432495579733760, 31088085522824574720, 56673245110142814720⟩,
   ⟨7, 5, 5, 185594524843855680000, 31088085522824574720, 56673245110142814720, -10105432495579733760⟩,
   ⟨7, 6, 6, 768492637823520072960, -30907169851548211200, 28237783099663795200, -51895764280148597760⟩,
   ⟨7, 8, 7, 768492637823520072960, -51895764280148597760, -30907169851548211200, 28237783099663795200⟩]
def cert9_140 : List Row :=
  [⟨2, 0, 0, 706057262541387834, -691156866868191570, 228237817507675206, 291585694560684216⟩,
   ⟨3, 0, 0, 3265703611158562266, -8163455535043328663, 922012321453590444, 4859722086576546897⟩,
   ⟨7, 0, 0, 582122214746086476, -140446297054789110, 20941096621789344, 80643357663717618⟩,
   ⟨2, 1, 1, 39052252889572019130, 7415621071015994396, 10587281387646888950, -25322927085158064764⟩,
   ⟨2, 5, 4, 43318088906797759956, 4624659967893718830, 17944099155493766838, -17931418052501985108⟩,
   ⟨2, 6, 5, 302639117524513308, 53762238442478412, 69887554030250495, -133600169313050286⟩,
   ⟨3, 4, 3, 733341095159199912, 11880045198899724, 189577331436679494, 208749990969170574⟩,
   ⟨3, 5, 4, 733341095159199912, 189577331436679494, 208749990969170574, 11880045198899724⟩,
   ⟨3, 8, 7, 1165754604729321222, -63427359960227340, 195327841849506828, 355998642570418848⟩,
   ⟨7, 5, 5, 1165754604729321222, 195327841849506828, 355998642570418848, -63427359960227340⟩,
   ⟨7, 6, 6, 4826922771322443792, -194107857148124304, 177395251190350116, -325996494525739884⟩,
   ⟨7, 8, 7, 4826980418739549026, -325996494525739884, -194107857148124304, 177395251190350116⟩]
def cert9_141 : List Row :=
  [⟨0, 1, 0, 2717762563108740, 1122190341351156, -2660623619733408, 879060667312800⟩,
   ⟨0, 8, 7, 2805668629840020, -332647719186304, -187532942360064, 322322244681360⟩,
   ⟨2, 1, 1, 609046825542249684, 104134991750986476, 156076191156013813, -371085719886026911⟩,
   ⟨2, 5, 4, 680066723915872056, 197348978889385222, 281533329653517718, -364349288659425941⟩,
   ⟨2, 6, 5, 115523222696023800, 62668234972729512, 49979726790625338, -85446161963916348⟩,
   ⟨3, 4, 3, 5936589706585776, 253462492408524, 1482682325534256, 1610082422246256⟩,
   ⟨3, 5, 4, 2855482067654412, 807270712815588, 833961033076752, 0⟩,
   ⟨3, 8, 7, 4487604706631844, -244671885735396, 751079776042260, 1369869539895780⟩,
   ⟨7, 5, 5, 4487604706631844, 751079776042260, 1369869539895780, -244671885735396⟩,
   ⟨7, 6, 6, 18583342506992592, -747201567215880, 683365018756260, -1255591653145116⟩,
   ⟨7, 8, 7, 18583490548568388, -1255591653145116, -747201567215880, 683365018756260⟩]
def cert9_142 : List Row :=
  [⟨1, 0, 0, 498030384653048406852, 200887126447051127160, -475884484226973789660, 155967708983636620224⟩,
   ⟨2, 0, 0, 3760585831160425552824, -4825455203659129051104, 1372919638949811025920, 2236594534158448410552⟩,
   ⟨3, 0, 0, 9334185662825670513636, -3581011027016287885944, 1093856056087907801304, 3676918735891842944958⟩,
   ⟨7, 0, 0, 203288009039351614224, -89719288905635628624, 36121162375862445420, 46944366560827924881⟩,
   ⟨1, 4, 3, 670844120456519564940, 933549750714287657676, -1545915744075670052569, 170889376934538748332⟩,
   ⟨1, 6, 5, 7325810714325050105004, 625448179269736980696, -717927965626221693644, -792822477342918567858⟩,
   ⟨1, 8, 7, 344554878139012776312, 50435553142716231105, -87984211236926078844, 16940667419945967852⟩,
   ⟨2, 5, 4, 165210940927852949052, 28139805099798516432, 80795827473917010210, -98047661715441467568⟩,
   ⟨2, 6, 5, 203288009039351614224, 36121162375862445420, 46944366560827924881, -89719288905635628624⟩,
   ⟨3, 4, 3, 492604323579993087540, 7981357276063928988, 127323154016577143856, 140223079292635100916⟩,
   ⟨3, 5, 4, 498251212719975076824, 140762119232400202152, 145521581295975014592, 0⟩,
   ⟨3, 8, 7, 783024778455267910716, -42619816916847304596, 131166304660317761604, 239093702748175959684⟩,
   ⟨7, 5, 5, 783024778455267910716, 131166304660317761604, 239093702748175959684, -42619816916847304596⟩,
   ⟨7, 6, 6, 3242260772350776148896, -130383200086846713468, 119129982064073347752, -218935254924441372240⟩,
   ⟨7, 8, 7, 3242260772350776148896, -218935254924441372240, -130383200086846713468, 119129982064073347752⟩]
def cert9_143 : List Row :=
  [⟨0, 8, 7, 147176226478120896, -933311510276851, -35227672396206942, 15183590129954505⟩,
   ⟨1, 4, 3, 324604361412240, 186053719346040, -236723668444536, 46315500347844⟩,
   ⟨1, 6, 5, 5946593557481304, 966291763667412, 1454593237420180, -3535812385529424⟩,
   ⟨1, 8, 7, 154223673400871928, 18820503525881113, -27222034294189644, 3435660064264428⟩,
   ⟨2, 5, 4, 3073844958982980, 847138211490480, 4503044733038442, -7539572085321222⟩,
   ⟨2, 6, 5, 440986900747848, 78380077511736, 101867710166768, -194762616847344⟩,
   ⟨3, 4, 3, 1068819238796400, 17417795002608, 276309566177736, 304191807189816⟩,
   ⟨3, 5, 4, 1075152982433712, 278288861064396, 305207271522972, 19001230911936⟩,
   ⟨3, 8, 7, 1698630871731612, -92631000695688, 284319889013160, 518575260304920⟩,
   ⟨7, 5, 5, 1698630871731612, 284319889013160, 518575260304920, -92631000695688⟩,
   ⟨7, 6, 6, 72107874720053844, -283039168792380, 258439360915320, -475030772798400⟩,
   ⟨7, 8, 7, 7033622309234976, -475030772798400, -283039168792380, 258439360915320⟩]
def cert9_144 : List Row :=
  [⟨7, 0, 0, 397380121520327795850, -57325490737040766240, -17869148645626308030, 35223779980523149015⟩,
   ⟨4, 1, 1, 5356559781358705920, 3071593720779118080, -3907970898178767420, 762923478474767610⟩,
   ⟨7, 2, 2, 1400699550951709542534, -664185474946464479814, 234626331865451105580, 231853814512900955960⟩,
   ⟨4, 3, 3, 17846615040776842320, 0, 5041089313466185980, 5212400694433552620⟩,
   ⟨7, 3, 3, 881241498830128792356, -371730441028821684810, 344454237004048125666, 278375900270126388966⟩,
   ⟨4, 5, 4, 193315992324531061986, 90576766953511646574, -74271591896010677220, 161205409093077689340⟩,
   ⟨4, 6, 5, 28047899864770675890, 8562769842796969800, -1525846956949535220, 4697972574077682900⟩,
   ⟨4, 8, 7, 34882020306972919080, -2472958162019935590, 9847185319216515270, 18126675558191630430⟩,
   ⟨7, 5, 5, 28047899864770675890, 4697972574077682900, 8562769842796969800, -1525846956949535220⟩,
   ⟨7, 6, 6, 116131761221332136280, -4670894376653535030, 4266669097823323620, -7841694487614067080⟩,
   ⟨7, 8, 7, 116131761221332136280, -7841694487614067080, -4670894376653535030, 4266669097823323620⟩]
def cert9_145 : List Row :=
  [⟨0, 1, 0, 18225402992490004080, 7526945764603151964, -17841572872161059868, 5891922901511990574⟩,
   ⟨0, 2, 1, 18225402992490004080, -17841572872161059868, 5891922901511990574, 7526945764603151964⟩,
   ⟨0, 3, 2, 372779071863781595166, -177204780678199575740, 93056624073504297276, 147540897039512204841⟩,
   ⟨0, 8, 7, 18660149353270747014, -1825275726086459680, -1825151388502938804, 2151537545245238304⟩,
   ⟨4, 1, 1, 5747007447918409596, 3295550696095792806, -4192103797198094778, 817270936482717948⟩,
   ⟨7, 2, 2, 368361498795825589824, -137901762490954086036, 60325300578365731986, 36133580122946833578⟩,
   ⟨4, 3, 3, 18930397091053371000, 306802987337761530, 4893181261880554104, 5388607066410430632⟩,
   ⟨7, 3, 3, 5737868635529625210, -1197184422930754566, 3692080205068891944, 1247192458424661672⟩,
   ⟨4, 5, 4, 18930397091053371000, 5388607066410430632, 306802987337761530, 4893181261880554104⟩,
   ⟨4, 6, 5, 30091498107013044702, 9188423084609215524, -1638458506846343490, 5040247024271496114⟩,
   ⟨4, 8, 7, 150570404582282816670, -17120657482082492184, 57980542428329052378, 104700762449048772006⟩,
   ⟨7, 5, 5, 30091498107013044702, 5040247024271496114, 9188423084609215524, -1638458506846343490⟩,
   ⟨7, 6, 6, 124598568108686318724, -5010680278307781924, 4578545006780977386, -8414235120816481110⟩,
   ⟨7, 8, 7, 124598568108686318724, -8414235120816481110, -5010680278307781924, 4578545006780977386⟩]
def cert9_146 : List Row :=
  [⟨1, 0, 0, 10844175789288981720, 4479098847068157440, -10616606400981311000, 3505735777431089160⟩,
   ⟨7, 0, 0, 4648040118899534700, -2051476836686120340, 825762174555502800, 1073317055420774115⟩,
   ⟨1, 2, 1, 10844175789288981720, 3505735777431089160, 4478260455109548625, -10615381058887959655⟩,
   ⟨1, 6, 5, 80267976247757051376, 12410204559721261020, -6092605926160483492, -9362582695932267648⟩,
   ⟨1, 8, 7, 34894160315586944820, 4389318250826581170, -8577083273691146760, 124698429389947140⟩,
   ⟨7, 2, 2, 62119836313152597000, -1989336147792802200, 9384912229304282580, -8271622763666178300⟩,
   ⟨4, 3, 3, 11263312650616396020, 182251550646845820, 2911437242713113660, 3206292726253891680⟩,
   ⟨7, 3, 3, 3413984424702699960, -712324138454948880, 2196610794638299620, 742061731038853680⟩,
   ⟨4, 5, 4, 11263312650616396020, 3206292726253891680, 182251550646845820, 2911437242713113660⟩,
   ⟨4, 6, 5, 17904025330135219800, 5467129467802063740, -974649596937479820, 2999165274091915740⟩,
   ⟨4, 8, 7, 3413984424702699960, 742061731038853680, -712324138454948880, 2196610794638299620⟩,
   ⟨7, 5, 5, 17904025330135219800, 2999165274091915740, 5467129467802063740, -974649596937479820⟩,
   ⟨7, 6, 6, 74134675952935162740, -2981501912069338140, 2724061915225591560, -5006287446143563440⟩,
   ⟨7, 8, 7, 74134208136343154436, -5006287446143563440, -2981501912069338140, 2724061915225591560⟩]
def cert9_147 : List Row :=
  [⟨0, 2, 1, 35954182340641619670, -35196369670193588947, 11623274882220193500, 14848385515012248139⟩,
   ⟨0, 3, 2, 17592295796890787280, -31172034960528168630, 3159220551838233960, 19852369731640276740⟩,
   ⟨0, 8, 7, 36810406192213864980, -3600086795818097200, -3601049385870454980, 4245022130897809800⟩,
   ⟨1, 2, 1, 35954182340641619670, 11623274882220193500, 14849218123477122000, -35197586559488404590⟩,
   ⟨1, 6, 5, 239361492779495005920, 27472801389317220090, 6190075373303316514, -67862396215054540716⟩,
   ⟨1, 8, 7, 174420214242414148470, 30020420943406174428, -65355871815357625383, 11022618689548938780⟩,
   ⟨7, 2, 2, 196147456263971009490, -4746050253150034290, 29523118200839291490, -27168072881313671450⟩,
   ⟨4, 3, 3, 37344643671272432880, 604987847906864730, 9652371750017638950, 10630446946695957150⟩,
   ⟨7, 3, 3, 11318615130648956130, -2362195988485992120, 7282956336138963480, 2460568506662816550⟩,
   ⟨4, 5, 4, 37344643671272432880, 10630446946695957150, 604987847906864730, 9652371750017638950⟩,
   ⟨4, 6, 5, 59361003348799577040, 18126533275949355180, -3231414805765067460, 9943951601465661780⟩,
   ⟨4, 8, 7, 11318615130648956130, 2460568506662816550, -2362195988485992120, 7282956336138963480⟩,
   ⟨7, 5, 5, 59361003348799577040, 9943951601465661780, 18126533275949355180, -3231414805765067460⟩,
   ⟨7, 6, 6, 245796856863277234130, -9886281132740579490, 9030676089059135610, -16597458977779021650⟩,
   ⟨7, 8, 7, 245795328585340759610, -16597458977779021650, -9886281132740579490, 9030676089059135610⟩]
def cert9_148 : List Row :=
  [⟨2, 0, 0, 8000243531056309030344, -10122751434173797077764, 2759369122343577237186, 4762268191846322428124⟩,
   ⟨7, 0, 0, 485384210508555836016, -214253862696441928206, 86245954759784714664, 112093475808363605479⟩,
   ⟨2, 1, 1, 1132372136912522233728, 366043877759551405260, 467675815268710198458, -1108518396933279451350⟩,
   ⟨4, 1, 1, 799422637142190544560, 634054940436514536996, -819838000187488421370, -14254937705313254334⟩,
   ⟨2, 5, 4, 13995694878001343597706, 1648128677004258068928, 5527388736712122375543, -5400758936141169902070⟩,
   ⟨2, 6, 5, 485384210508555836016, 86245954759784714664, 112093475808363605479, -214253862696441928206⟩,
   ⟨4, 3, 3, 14259512958837576720510, -3130570565504046000798, 8783537831509615658345, 5591299985495737973687⟩,
   ⟨7, 3, 3, 356516708338412396082, -74426534049349101774, 229368394635241408932, 77512975663062327696⟩,
   ⟨4, 5, 4, 1189678419144937326528, 347462938640062902888, 0, 336101345293114519272⟩,
   ⟨4, 6, 5, 1869617457832542402600, 570913836740435362020, -101790283815327308586, 313183046097371453850⟩,
   ⟨4, 8, 7, 11706979415087707369608, -679698584443041129347, 2870510830524952145221, 4988296969773362271642⟩,
   ⟨7, 5, 5, 1869617457832542402600, 313183046097371453850, 570913836740435362020, -101790283815327308586⟩,
   ⟨7, 6, 6, 7741434033924164367486, -311316378227594991636, 284464291695834776724, -522776559665206684068⟩,
   ⟨7, 8, 7, 7741434033924164367486, -522776559665206684068, -311316378227594991636, 284464291695834776724⟩]
def cert9_149 : List Row :=
  [⟨0, 1, 0, 27571879073749823736, 11387401790910696936, -26991168232314767712, 8912722826586576228⟩,
   ⟨0, 3, 2, 85189601244556128012, -209310281669345831348, 23535768927284536692, 124972056128938832850⟩,
   ⟨0, 8, 7, 28227301251509857728, -2761004330615825404, -2760923474191231272, 3255037084885971924⟩,
   ⟨2, 1, 1, 27571879073749823736, 8912722826586576228, 11387401790910696936, -26991168232314767712⟩,
   ⟨4, 1, 1, 82070402952988297848, 76201953117712233150, -99137872068717439309, -9554561125014796044⟩,
   ⟨2, 5, 4, 395710010275317884916, 46514598801964692168, 156129880850972250558, -152368676480043135420⟩,
   ⟨2, 6, 5, 11817975018678333120, 2100407341681766964, 2729369254493371259, -5216209663416643584⟩,
   ⟨4, 3, 3, 268868882398938818964, -102469993739540236656, 222916796545063966776, 125600230657477852428⟩,
   ⟨7, 3, 3, 8680098893029258464, -1811749905880715724, 5584672390292103108, 1887051845654903004⟩,
   ⟨4, 5, 4, 28636515616380759780, 8151804107711528880, 463549882198158756, 7401516250922249148⟩,
   ⟨4, 6, 5, 45519579640909303776, 13899704526278855592, -2477359993139610348, 7625650259897183052⟩,
   ⟨4, 8, 7, 265637658976740894888, -15338201544069492528, 65005654542396739248, 113328607280409193596⟩,
   ⟨7, 5, 5, 45519579640909303776, 7625650259897183052, 13899704526278855592, -2477359993139610348⟩,
   ⟨7, 6, 6, 188484815653504075860, -7579804667152310208, 6925837905034970592, -12728094933909882912⟩,
   ⟨7, 8, 7, 188484815653504075860, -12728094933909882912, -7579804667152310208, 6925837905034970592⟩]
def cert9_150 : List Row :=
  [⟨1, 0, 0, 21600820950568139808, 8921706534709541496, -21146393406069029736, 6982489097403996528⟩,
   ⟨2, 0, 0, 21600820950568139808, -21146393406069029736, 6982489097403996528, 8921706534709541496⟩,
   ⟨7, 0, 0, 9258276840337290744, -4086197880054246792, 1645246712313043092, 2138075513500916649⟩,
   ⟨1, 6, 5, 206242138396033218864, 33035819133867882269, 13051418277968706317, -66704945839438306912⟩,
   ⟨1, 8, 7, 65538918163703174124, 12220958111788834507, -26736399706473745200, 5527955952963069912⟩,
   ⟨2, 5, 4, 6811850641939471260, 968167921111557804, 3905729255910797730, -4967677815769388016⟩,
   ⟨2, 6, 5, 9258276840337290744, 1645246712313043092, 2138075513500916649, -4086197880054246792⟩,
   ⟨4, 3, 3, 169482824294583627960, -2427263591099664240, 57884361968913532900, 50331416138537731900⟩,
   ⟨7, 3, 3, 6799988075516803728, -1418945445172924020, 4375461999745447380, 1478139254880683076⟩,
   ⟨4, 5, 4, 22436675630811482832, 6386940654023854980, 363177033555513672, 5798969970465551220⟩,
   ⟨4, 6, 5, 35664349697195216976, 10889835976008794376, -1941810872879731392, 5973580506994680096⟩,
   ⟨4, 8, 7, 6799988075516803728, 1478139254880683076, -1418945445172924020, 4375461999745447380⟩,
   ⟨7, 5, 5, 35664349697195216976, 5973580506994680096, 10889835976008794376, -1941810872879731392⟩,
   ⟨7, 6, 6, 147672526870240926048, -5939495757318689676, 5425755380706241944, -9971855835916214592⟩,
   ⟨7, 8, 7, 147672526870240926048, -9971855835916214592, -5939495757318689676, 5425755380706241944⟩]
def cert9_151 : List Row :=
  [⟨0, 3, 2, 280295121651874560, -222793080314555520, 39938046454817280, 170704009108886400⟩,
   ⟨0, 8, 7, 897549290354566080, -87790475507845440, -87783534589101120, 103525538301218880⟩,
   ⟨1, 6, 5, 7695656877553907178, 986498899292712960, 722467917592333044, -2930139948799361274⟩,
   ⟨1, 8, 7, 4073473729622912020, 765996647671508025, -1698989890120786540, 344101252438722240⟩,
   ⟨2, 5, 4, 276432500370660480, 39318569456886720, 158503293689751360, -201621542914693440⟩,
   ⟨2, 6, 5, 375767458979996160, 66757756482869760, 86769292837587360, -165837636328351680⟩,
   ⟨4, 3, 3, 6496386539033492990, 384002859070131840, 1583856924414811200, 1707948458259915550⟩,
   ⟨7, 3, 3, 275995222489768320, -57611360807542080, 177607699289032320, 60006883111560000⟩,
   ⟨4, 5, 4, 910594747134515520, 259204385599568640, 14758128480110400, 235364819390205120⟩,
   ⟨4, 6, 5, 1447426225576457280, 441978618111750720, -78782898207404160, 242470584954702720⟩,
   ⟨4, 8, 7, 275995222489768320, 60006883111560000, -57611360807542080, 177607699289032320⟩,
   ⟨7, 5, 5, 1447426225576457280, 242470584954702720, 441978618111750720, -78782898207404160⟩,
   ⟨7, 6, 6, 5993330635507944960, -241049431841803200, 220200647163552000, -404700678765694080⟩,
   ⟨7, 8, 7, 5993200660208440518, -404700678765694080, -241049431841803200, 220200647163552000⟩]
def cert9_152 : List Row :=
  [⟨3, 0, 0, 169528644836125344, -123736424679240912, 24113988274104036, 97253109733576608⟩,
   ⟨7, 0, 0, 81379471054137214728, -16824256546150646208, 6319569957289183980, 12218819494407035587⟩,
   ⟨4, 1, 1, 204116385592921032, 206618571704008044, -313725423202484832, 29959803613280772⟩,
   ⟨7, 2, 2, 95668400027768063496, -24842315539469880438, 10157878443525052023, 757533793291968203⟩,
   ⟨3, 5, 4, 558762516169643016, 144440354005491852, 159076072843793028, 9012298647897468⟩,
   ⟨3, 8, 7, 888320355915731508, -48471552187340436, 148595467849514532, 271099686354321132⟩,
   ⟨4, 5, 4, 47452663042029912744, 12325781422664175312, 3101205037433258448, 11461208123734255656⟩,
   ⟨4, 6, 5, 888320355915731508, 271099686354321132, -48471552187340436, 148595467849514532⟩,
   ⟨4, 8, 7, 8122029686868677580, 5040522421582776816, -7113307870455904428, 7668491846804215812⟩,
   ⟨7, 5, 5, 888320355915731508, 148595467849514532, 271099686354321132, -48471552187340436⟩,
   ⟨7, 6, 6, 3677748575259564036, -147850412953344948, 135219276238338072, -248447151915011280⟩,
   ⟨7, 8, 7, 3677748575259564036, -248447151915011280, -147850412953344948, 135219276238338072⟩]
def cert9_153 : List Row :=
  [⟨0, 1, 0, 35292010012943519472, 9091489244476861469, -21598249933397327411, 6062245289680114080⟩,
   ⟨0, 2, 1, 781921051253924400, -765448147610044080, 252729021694269120, 322955610912916800⟩,
   ⟨0, 8, 7, 800453067853289760, -78318541885816960, -78246292308431520, 92334959898592320⟩,
   ⟨4, 1, 1, 12918874682713140960, 17131147411100859318, -26124666048453528283, 150640368848642400⟩,
   ⟨7, 2, 2, 9335619339142981248, -551733897703912560, 794600852085069120, -1221199929918657312⟩,
   ⟨3, 5, 4, 812049125023652880, 209921147093395920, 231176658631595040, 13113298295457360⟩,
   ⟨3, 8, 7, 1290847074356963760, -70226589218647680, 216264234990323520, 394157569426267920⟩,
   ⟨4, 5, 4, 821369320506374640, 239893727207447040, 0, 232029517773340560⟩,
   ⟨4, 6, 5, 10168441646015518320, 3944176679048555040, -1778965219172996400, 1214449521234571440⟩,
   ⟨4, 8, 7, 24171062735271549552, -1404696395203863272, 5910521177170690080, 10178847739129283116⟩,
   ⟨7, 5, 5, 1290847074356963760, 216264234990323520, 394157569426267920, -70226589218647680⟩,
   ⟨7, 6, 6, 5345132109340929360, -215014742299069440, 196420797490516560, -360995013406350960⟩,
   ⟨7, 8, 7, 5345132109340929360, -360995013406350960, -215014742299069440, 196420797490516560⟩]
def cert9_154 : List Row :=
  [⟨1, 0, 0, 3711506215750391517228, 1532933508836087659224, -3633382891762807399524, 1199727892440036595944⟩,
   ⟨3, 0, 0, 1170391125548433431412, -853683708387148439724, 166457787832466574444, 671113537533100719918⟩,
   ⟨7, 0, 0, 1590830757133066629180, -702137426378038169904, 282670284303623861568, 367371419283938523069⟩,
   ⟨1, 2, 1, 3711506215750391517228, 1199727892440036595944, 1532891020819318485755, -3633320793892144761377⟩,
   ⟨1, 6, 5, 34815687704887449972360, 5410872072444382872300, -3222797338606908779188, -3180689024755914368928⟩,
   ⟨1, 8, 7, 10560803805369368072508, 1579894747572048980212, -3252815330097148668468, 378460501060184470620⟩,
   ⟨7, 2, 2, 28512986475804269485956, -1016899864518885382728, 4368422879903251328544, -3713011114306496473472⟩,
   ⟨3, 5, 4, 3854948418507677708448, 996477584804288704656, 1097362800951343930080, 62401410239045405220⟩,
   ⟨3, 8, 7, 6127818485474258792604, -333563902005079075176, 1026434075403384298728, 1871069817661143267168⟩,
   ⟨4, 5, 4, 3854948418507677708448, 1097362800951343930080, 62401410239045405220, 996477584804288704656⟩,
   ⟨4, 6, 5, 6127818485474258792604, 1871069817661143267168, -333563902005079075176, 1026434075403384298728⟩,
   ⟨4, 8, 7, 1168446146527995652548, 253967749701293885796, -243770703894868284288, 751896472984238012508⟩,
   ⟨7, 5, 5, 6127818485474258792604, 1026434075403384298728, 1871069817661143267168, -333563902005079075176⟩,
   ⟨7, 6, 6, 25372899647950971207168, -1020465659389687977312, 932270122617693933348, -1713364435420646697612⟩,
   ⟨7, 8, 7, 25372362627817687199424, -1713364435420646697612, -1020465659389687977312, 932270122617693933348⟩]
def cert9_155 : List Row :=
  [⟨0, 2, 1, 24763786325250092820, -24242291709488604056, 8004786305099272290, 10227819486153183812⟩,
   ⟨0, 8, 7, 25557165117139419540, -3028996154667834690, -1708469102988947880, 2940234755737575870⟩,
   ⟨1, 2, 1, 24763786325250092820, 8004786305099272290, 10227622998045176010, -24242004534561515730⟩,
   ⟨1, 6, 5, 230339753425795818840, 24075214674902964090, -3538858471651229878, -51904779458856616248⟩,
   ⟨1, 8, 7, 106289718723460420260, 16689338416278473809, -35394768055626468024, 4638561232125665880⟩,
   ⟨7, 2, 2, 180163277673964454730, -3910546033886312100, 27489898963858446990, -25164570066769391170⟩,
   ⟨3, 5, 4, 39111095131419153150, 20902826465856863640, 14633556268015493550, -6974746225856595270⟩,
   ⟨3, 8, 7, 40886054786569280400, -2225743059632699250, 6848659455955734690, 12484446387144831540⟩,
   ⟨4, 5, 4, 26015837231200436550, 7598297269926726930, 0, 7350023410088336460⟩,
   ⟨4, 6, 5, 40886054786569280400, 12484446387144831540, -2225743059632699250, 6848659455955734690⟩,
   ⟨4, 8, 7, 8712516250136910330, 2702397511676879730, -3292972769745188460, 5316990255871936740⟩,
   ⟨7, 5, 5, 40886054786569280400, 6848659455955734690, 12484446387144831540, -2225743059632699250⟩,
   ⟨7, 6, 6, 169292834511941121030, -6809083324709250060, 6220167005567375640, -11431867137678025920⟩,
   ⟨7, 8, 7, 169292834511941121030, -11431867137678025920, -6809083324709250060, 6220167005567375640⟩]
def cert9_156 : List Row :=
  [⟨2, 0, 0, 5824908626968073412, -5702185960800702912, 1883056589672132952, 2405622620388182580⟩,
   ⟨3, 0, 0, 43821318744379988658, -24815015146435457493, 16356967837451809722, 17546865126341407065⟩,
   ⟨7, 0, 0, 2496669920508985452, -1102049542182987090, 443765160861211728, 576632900765084856⟩,
   ⟨2, 1, 1, 69066843847002108954, 25360568850563546598, 41362336079313032961, -89175235043131714953⟩,
   ⟨4, 1, 1, 35798692611686644332, 14236944936016499550, -14032109649577142970, 4270748782624493400⟩,
   ⟨2, 5, 4, 170092058253684439950, 19880090137784682036, 66908043718475152725, -65046449303359051374⟩,
   ⟨2, 6, 5, 2496669920508985452, 443765160861211728, 576632900765084856, -1102049542182987090⟩,
   ⟨3, 5, 4, 6049736551386696168, 1563977657636969652, 1722001765515788988, 98178132933896400⟩,
   ⟨3, 8, 7, 9616548120875152380, -523289448537667812, 1611103161445239924, 2936507956052841324⟩,
   ⟨4, 5, 4, 6118952135105093130, 1787119479337814622, 0, 1728916920965915604⟩,
   ⟨4, 6, 5, 15656466858968458908, 4860308470892541282, -781497938153815344, 2741248975200192072⟩,
   ⟨4, 8, 7, 34595047900005824616, -1941514430213044302, 8392757693854133754, 14927985112598947620⟩,
   ⟨7, 5, 5, 9616548120875152380, 1611103161445239924, 2936507956052841324, -523289448537667812⟩,
   ⟨7, 6, 6, 39819578045994371394, -1601285348151850284, 1463274944141915916, -2689099061059422396⟩,
   ⟨7, 8, 7, 39819390678601065686, -2689099061059422396, -1601285348151850284, 1463274944141915916⟩]
def cert9_157 : List Row :=
  [⟨0, 1, 0, 429801705317901744828, 237715220448367457796, -519178449207399829848, 150244078821609528756⟩,
   ⟨0, 8, 7, 193742448793892166168, -18945185066553980520, -18955634256450679788, 22348405837525111344⟩,
   ⟨2, 1, 1, 1786606507456831880820, 654095977802066155356, 1066155448531468131252, -2299439366398424633760⟩,
   ⟨4, 1, 1, 65931173112819550536, 32244373239763469148, -39126589676271305208, 11224841300569636740⟩,
   ⟨2, 5, 4, 4115822955275056789764, 481959238579195244868, 1620640614659132202318, -1577554387896598871760⟩,
   ⟨2, 6, 5, 81105808194341510580, 14415059354415744024, 18731981403469405071, -35801335937606315076⟩,
   ⟨3, 5, 4, 196561318714486345620, 50807176413104671560, 55949540780093324364, 3190218053846107284⟩,
   ⟨3, 8, 7, 312438815749690189560, -17014496287179238848, 52330299505105894272, 95402711324540732112⟩,
   ⟨4, 5, 4, 196561318714486345620, 55949540780093324364, 3190218053846107284, 50807176413104671560⟩,
   ⟨4, 6, 5, 2492943194006109588744, 696767254204833135324, -97597041202847578392, 405720672495016702824⟩,
   ⟨4, 8, 7, 4108171894502375051352, 613766179472988228331, -513299175228218374645, 1667780477704757664938⟩,
   ⟨7, 5, 5, 312438815749690189560, 52330299505105894272, 95402711324540732112, -17014496287179238848⟩,
   ⟨7, 6, 6, 1293692498946704764908, -52022497576474617192, 47530149704732139588, -87351208617214842300⟩,
   ⟨7, 8, 7, 1293692498946704764908, -87351208617214842300, -52022497576474617192, 47530149704732139588⟩]
def cert9_158 : List Row :=
  [⟨1, 0, 0, 9985797928302996800, 3017733827471886600, -7086270796544185400, 2066564975400464000⟩,
   ⟨2, 0, 0, 4510862935691343000, -4415820442718916000, 1458049321677001900, 1863063734712133800⟩,
   ⟨3, 0, 0, 28992590631888891700, -11348789826641007048, 3454916468897686100, 11523140878543411558⟩,
   ⟨7, 0, 0, 1933261786539136900, -853432847152408600, 343615166900313000, 446516942945459925⟩,
   ⟨1, 6, 5, 53474905416221014880, 4552535413379253300, -6994577841182166620, -3160772138083021000⟩,
   ⟨1, 8, 7, 24927940015768097000, 2332379332348347975, -3869204258777496100, -935559309028582700⟩,
   ⟨2, 5, 4, 1422469311487324100, 202269920941319000, 815604162595201350, -1037425365599030100⟩,
   ⟨2, 6, 5, 1933261786539136900, 343615166900313000, 446516942945459925, -853432847152408600⟩,
   ⟨3, 5, 4, 4685107506140792500, 1210938839948691700, 1333710006734813400, 75790295678012300⟩,
   ⟨3, 8, 7, 7447432269839408000, -405514636682355200, 1247507980155729600, 2274196267740227600⟩,
   ⟨4, 5, 4, 4685107506140792500, 1333710006734813400, 75790295678012300, 1210938839948691700⟩,
   ⟨4, 6, 5, 29157963924711614300, 10459305015675318078, -3671277630194121183, 4143676219717176423⟩,
   ⟨4, 8, 7, 1420032324488031100, 308681488045230300, -296337619114028800, 913626426034945700⟩,
   ⟨7, 5, 5, 7447432269839408000, 1247507980155729600, 2274196267740227600, -405514636682355200⟩,
   ⟨7, 6, 6, 30836902392953834100, -1240182683940207700, 1133094512371275300, -2082405390895868500⟩,
   ⟨7, 8, 7, 30836884150102194780, -2082405390895868500, -1240182683940207700, 1133094512371275300⟩]
def cert9_159 : List Row :=
  [⟨0, 8, 7, 217871470564579524, -21307090407960192, -21313902137630256, 25128470752866096⟩,
   ⟨1, 6, 5, 924627591279322392, 141329767194487872, 9930366570674968, -228599944794930324⟩,
   ⟨1, 8, 7, 3381415083665904516, 722776856965256237, -1073367887010303594, 629034285179312628⟩,
   ⟨2, 5, 4, 67100646047382948, 9536421538089600, 38480002748324382, -48945683544244872⟩,
   ⟨2, 6, 5, 91215872011827024, 16199996087829708, 21060590940524751, -40255619417660724⟩,
   ⟨3, 5, 4, 221030410199071704, 57135085540079316, 62920169084000844, 3576158076783600⟩,
   ⟨3, 8, 7, 351345610517066088, -19120525183869648, 58859354699061840, 107284742303508000⟩,
   ⟨4, 5, 4, 221030410199071704, 62920169084000844, 3576158076783600, 57135085540079316⟩,
   ⟨4, 6, 5, 3037970253054951060, 1157821811978900398, -528935865401248334, 350577868395769398⟩,
   ⟨4, 8, 7, 146050295855842224, -47641163271887724, 136525794844675236, 266519140935759096⟩,
   ⟨7, 5, 5, 351345610517066088, 58859354699061840, 107284742303508000, -19120525183869648⟩,
   ⟨7, 6, 6, 1454787501447786044, -58505946136179696, 53453345653409724, -98237062369245492⟩,
   ⟨7, 8, 7, 1454793026162491092, -98237062369245492, -58505946136179696, 53453345653409724⟩]
def cert9_160 : List Row :=
  [⟨7, 0, 0, 6213341833663860, -2742387456724470, 1104138036832752, 1434900577606380⟩,
   ⟨5, 2, 2, 13501576412292690, 3161056898200086, 17813602936084467, -29139986476499626⟩,
   ⟨7, 2, 2, 103336480046062797, -6105082946223474, 9086050415553534, -13449738421874042⟩,
   ⟨5, 3, 3, 140491694249004936, 30398980642746255, 40931513134753911, 968173083412362⟩,
   ⟨7, 3, 3, 4563291681965844, -952267749238656, 2936329918584498, 991975315619016⟩,
   ⟨5, 4, 4, 33784982086135248, 14416154986804815, -9881830199534760, 23505272300853111⟩,
   ⟨5, 6, 5, 12978752685744096, 25456230807368490, -4677417473877036, 13190139707665608⟩,
   ⟨7, 6, 6, 99102395910711297, -3985568898753168, 3641295375186822, -6692041084762818⟩,
   ⟨7, 8, 7, 99102545709290604, -6692041084762818, -3985568898753168, 3641295375186822⟩]
def cert9_161 : List Row :=
  [⟨0, 1, 0, 1428012612156238416, 589771191210350688, -1397946853084308912, 461636987078592864⟩,
   ⟨0, 2, 1, 1428012612156238416, -1397946853084308912, 461636987078592864, 589771191210350688⟩,
   ⟨0, 3, 2, 2142545901096319488, -4971635459930908219, 550669354810044624, 2998500008462369958⟩,
   ⟨0, 8, 7, 1473721441446404304, -174617554335784560, -98573531126971824, 169577537791307184⟩,
   ⟨5, 2, 2, 488984624020403280, 70504759742476752, 380746378491996888, -541294607055144096⟩,
   ⟨7, 2, 2, 10466485184679881280, -898533515585081376, 909461475985764240, -1178055435266645936⟩,
   ⟨5, 3, 3, 11592082807877233200, 2823629646271873824, 3044151226818650256, 692122649336650224⟩,
   ⟨7, 3, 3, 449544117193573248, -93802949429211792, 289285855276960080, 97719746535967248⟩,
   ⟨5, 4, 4, 6007359603652678656, 2729261240817033971, -2119804689687308156, 4716164963024667131⟩,
   ⟨5, 6, 5, 470623431672047808, 560820708887836320, -78917190966838224, 262104633975769200⟩,
   ⟨7, 6, 6, 9762274310023220832, -392629968101691936, 358697026523937024, -659227824374188608⟩,
   ⟨7, 8, 7, 9762274310023220832, -659227824374188608, -392629968101691936, 358697026523937024⟩]
def cert9_162 : List Row :=
  [⟨1, 0, 0, 4281316353057882600, 1768179440116349568, -4191038907607828584, 1383898340302770600⟩,
   ⟨7, 0, 0, 1834980576183276984, -809904582407494728, 326035774277391024, 423747384365435130⟩,
   ⟨1, 2, 1, 4281316353057882600, 1383898340302770600, 1768179440116349568, -4191038907607828584⟩,
   ⟨1, 4, 3, 1491407798144473440, 729345271057638480, -885084955054245792, 254057811013158768⟩,
   ⟨1, 6, 5, 12946578655099131504, 1210053259537463880, -1649052027815903832, -793282552755373296⟩,
   ⟨1, 8, 7, 1834980576183276984, 423747384365435130, -809904582407494728, 326035774277391024⟩,
   ⟨5, 2, 2, 2434288617768939624, 476091528201129456, 2883500889784575636, -4589525726002083460⟩,
   ⟨7, 2, 2, 31649011762374528900, -1884846665139641280, 2749039711365073896, -4117285484796084200⟩,
   ⟨5, 3, 3, 23527679884904713350, 5756343271465037685, 6213828226843460307, 1334947225455697392⟩,
   ⟨7, 3, 3, 1347756862985772624, -281202042922127712, 867242959923069576, 292950840905198784⟩,
   ⟨5, 4, 4, 4446774171154687680, 1265840159215545144, 71977963264232256, 1149359976954488376⟩,
   ⟨5, 6, 5, 3883150119831377472, 5405362046321984208, 281334647865503232, 632552100889905504⟩,
   ⟨7, 6, 6, 29268087218087553066, -1177114191602984712, 1075355999591111568, -1976344076068750080⟩,
   ⟨7, 8, 7, 29266912307428857810, -1976344076068750080, -1177114191602984712, 1075355999591111568⟩]
def cert9_163 : List Row :=
  [⟨0, 2, 1, 32140659207208860, -31464433877782752, 10389694732548516, 13274770758599196⟩,
   ⟨0, 3, 2, 28084447576907568, -59820870508429690, 6463482575357808, 36662037426492348⟩,
   ⟨0, 8, 7, 33170391875795328, -3930773542212132, -2217973466667420, 3816738916676532⟩,
   ⟨1, 2, 1, 32140659207208860, 10389694732548516, 13272794635088367, -31461545697266925⟩,
   ⟨1, 4, 3, 10135397517604128, 5811204517294176, -7391724427217592, 1441397666769984⟩,
   ⟨1, 6, 5, 190132211848016592, 16731160258583232, -20221923052835856, -18015190142114088⟩,
   ⟨1, 8, 7, 36456048801309942, 13833716513185168, -23519398025314347, 16501950661256676⟩,
   ⟨5, 2, 2, 10135397517604128, 1441397666769984, 5811204517294176, -7391724427217592⟩,
   ⟨7, 2, 2, 239248126442716335, -14246345768162508, 20772547387564896, -31127663241845988⟩,
   ⟨5, 3, 3, 33383636625546900, 8629000114278852, 9503050728873240, 540524125038744⟩,
   ⟨7, 3, 3, 10592676366001884, 5899011178956588, 12622492700535564, -1776064502580984⟩,
   ⟨5, 4, 4, 33765652621091160, 9861714416318688, 0, 9540136772308296⟩,
   ⟨5, 6, 5, 11510655101563464, 14834764435926204, -2210238944239788, 7078129206994692⟩,
   ⟨7, 6, 6, 219725617033784127, -8836543132753644, 8073162768096756, -14837045128436916⟩,
   ⟨7, 8, 7, 219725337520760148, -14837045128436916, -8836543132753644, 8073162768096756⟩]
def cert9_164 : List Row :=
  [⟨2, 0, 0, 768983068317890160, -752697054900476280, 248538726500533560, 317558627756942040⟩,
   ⟨7, 0, 0, 329614749817659180, -145511989446893580, 58535236630704960, 76109575988747595⟩,
   ⟨2, 1, 1, 17115203827121699796, 2957445624930375600, 4438584723810935103, -10533666236822613381⟩,
   ⟨2, 6, 5, 329614749817659180, 58535236630704960, 76109575988747595, -145511989446893580⟩,
   ⟨5, 3, 3, 51840633166488924324, 10992436841210425521, 15139131603966882909, 307664036081144820⟩,
   ⟨7, 3, 3, 253377324689765220, 141145449617586960, 301999335762044340, -42500645600642460⟩,
   ⟨5, 4, 4, 6356147801800682340, 2958110535687990870, -2397938453829221940, 5231753737731649650⟩,
   ⟨5, 6, 5, 2901624723869239620, 6683402259818716320, -1294194173356663740, 3541145786977687560⟩,
   ⟨7, 6, 6, 32862302153845496108, -1371683579352184980, 1611303774695563320, -2804498716314662640⟩,
   ⟨7, 8, 7, 5256723881535264180, -354987886663630080, -211364130656436660, 193173024572182440⟩]
def cert9_165 : List Row :=
  [⟨0, 1, 0, 80037947545953283656, 33058499538181739160, -78353077773313458192, 25870047690139052400⟩,
   ⟨0, 3, 2, 25239879861789511380, -18407533933368171900, 3588639948811596756, 14471849405403311166⟩,
   ⟨0, 8, 7, 943936489588068717510, -133110361157854085852, -17790632796141779112, 146271902978270831916⟩,
   ⟨2, 1, 1, 1580560413684072489900, 273519370885947099144, 410581921062029005484, -974142258807229906448⟩,
   ⟨2, 6, 5, 34307663244461327952, 6096044571086612604, 7922978494503483719, -15143927917073706828⟩,
   ⟨5, 3, 3, 1925534310229932220896, 869869175283718607079, 698514163871697145407, -288079564393602283764⟩,
   ⟨7, 3, 3, 25193446442858492568, -5260243030328273988, 16211896552487139504, 5478278214873927540⟩,
   ⟨5, 4, 4, 744573139250009798652, 347472534892525113980, -282998421693436510908, 616124732543229099920⟩,
   ⟨5, 6, 5, 179670797880796505976, 400839805594800681648, -76882205496616588992, 211510856576352262776⟩,
   ⟨7, 6, 6, 547151508646440958260, -22002807227741342772, 20104722776336635008, -36947734777967826120⟩,
   ⟨7, 8, 7, 547150995321541399250, -36947734777967826120, -22002807227741342772, 20104722776336635008⟩]
def cert9_166 : List Row :=
  [⟨1, 0, 0, 4369142476097687211, 1129571298305834389, -2681983434008558770, 752898958183560284⟩,
   ⟨2, 0, 0, 150111360263733792, -146959907511941832, 48532372377596184, 61998893097913464⟩,
   ⟨7, 0, 0, 64340740775774232, -28397144525606472, 11430404305148136, 14857254279393988⟩,
   ⟨1, 4, 3, 2052634869080670336, 1200897076611593760, -1843276197083247696, 745344128118407664⟩,
   ⟨1, 6, 5, 154932231229988520, 17818484207429136, -18363600359090448, -10357206881564928⟩,
   ⟨1, 8, 7, 64340740775774232, 14857254279393988, -28397144525606472, 11430404305148136⟩,
   ⟨2, 6, 5, 64340740775774232, 11430404305148136, 14857254279393988, -28397144525606472⟩,
   ⟨5, 3, 3, 5128692488620673049, 1240411803105315456, 1334526189488379657, 330527771583888648⟩,
   ⟨7, 3, 3, 47254756397139984, -9863195369121864, 30407260334857560, 10273513776758232⟩,
   ⟨5, 4, 4, 155920254254874648, 44386230778411368, 2521162201433568, 40304525463458256⟩,
   ⟨5, 6, 5, 692348617249084488, 641141768752399992, 418002918084303040, -587648843168083496⟩,
   ⟨7, 6, 6, 3064556866002723168, -134865142896956472, 152099574084748488, -266885460877430472⟩,
   ⟨7, 8, 7, 1026232260141638088, -69297890779944288, -41275513608604968, 37705489526073072⟩]
def cert9_167 : List Row :=
  [⟨0, 3, 2, 140384967759941520, -293860108619006160, 31575721792488720, 180710925813085080⟩,
   ⟨0, 8, 7, 5068734902561556345, -88625924982976332, -1023828482202714972, 816039286953142560⟩,
   ⟨1, 4, 3, 54765316616767680, 31404938822298720, -39946819859321760, 7784970913140960⟩,
   ⟨1, 6, 5, 1303383383717647428, 113122540662571440, -169600084868840832, -77594217808005360⟩,
   ⟨1, 8, 7, 74438148518894160, 17189305949623500, -32853178409509920, 13225433211513600⟩,
   ⟨2, 6, 5, 74438148518894160, 13225433211513600, 17189305949623500, -32853178409509920⟩,
   ⟨5, 3, 3, 180376874323393440, 46619652070585440, 51349181990789760, 2915606867083680⟩,
   ⟨7, 3, 3, 54675143208507360, -11406936144930480, 35182658122901520, 11883940406017680⟩,
   ⟨5, 4, 4, 5560090664394586110, 1623018302608656417, 33980346012763920, 1183449538609838139⟩,
   ⟨5, 6, 5, 143195372317388160, 115452020375963040, 70503190080172080, -95959535290357200⟩,
   ⟨7, 6, 6, 1187193035352619680, -47746819673839440, 43618165767063360, -80164159943424480⟩,
   ⟨7, 8, 7, 1187169603577525463, -80164159943424480, -47746819673839440, 43618165767063360⟩]
def cert9_168 : List Row :=
  [⟨3, 0, 0, 18400115494485648, -28274251546880724, 2688905766706236, 18626379540970320⟩,
   ⟨7, 0, 0, 20777908197275460, -9170427931631736, 3688912043580456, 4796943689870101⟩,
   ⟨5, 2, 2, 15288984855321408, 2170383993512196, 8766384991480536, -11148218123671860⟩,
   ⟨7, 2, 2, 3329100198062995818, -515252626807718646, 535829098262172309, -163034215506336223⟩,
   ⟨3, 4, 3, 2382538169073961908, 62104093520840448, 529714436041128492, 669687114140283456⟩,
   ⟨3, 8, 7, 80037539419451460, -4355582894829936, 13406620098852288, 24437190425244828⟩,
   ⟨5, 4, 4, 50345878044725976, 14331670028445756, 814819929304920, 13014896507170404⟩,
   ⟨5, 6, 5, 15259355039710320, 9822283875075672, 3317895222015528, -3185205178191960⟩,
   ⟨7, 6, 6, 469861274527248714, -19563085757220852, 17135557292512428, -31815014512405740⟩,
   ⟨7, 8, 7, 1025643474831713892, -89674636946957832, -45207691168617516, 51136828913936304⟩]
def cert9_169 : List Row :=
  [⟨0, 1, 0, 11307186906242458, 4669230373640448, -11068419443954026, 3655574063832614⟩,
   ⟨0, 2, 1, 11307186906242458, -11068419443954026, 3655574063832614, 4669230373640448⟩,
   ⟨0, 8, 7, 11668654314429112, -1382545722443930, -780415872109412, 1343066975372430⟩,
   ⟨5, 2, 2, 4941159983468940, 819105044239482, 5338804279881114, -8275061216162972⟩,
   ⟨7, 2, 2, 461703716250645176, -70591415063682946, 74087553819248046, -23242727857846630⟩,
   ⟨3, 4, 3, 403269577072536448, 2450682703210434, 85778824696470107, 117726087929250427⟩,
   ⟨3, 8, 7, 18668078255217776, -1015867119643838, 3127580655939894, 5700573162136314⟩,
   ⟨5, 4, 4, 24307488563829558, 8526934211982256, -3061971622865540, 10776592545601498⟩,
   ⟨5, 6, 5, 3559403835966440, 2290398990100144, 773783442601400, -742832104897344⟩,
   ⟨7, 6, 6, 77288171736145502, -3108398629421624, 2840258979311996, -5219722022805444⟩,
   ⟨7, 8, 7, 77297649701125854, -5219722022805444, -3108398629421624, 2840258979311996⟩]
def cert9_170 : List Row :=
  [⟨1, 0, 0, 2855900897940309912, 1179492981378173842, -2795744027182624102, 923200400770708368⟩,
   ⟨3, 0, 0, 900502731175109832, -656775883325046408, 128053697451104040, 516336121643966988⟩,
   ⟨7, 0, 0, 1224096245302733880, -540253087540155528, 217509218798462976, 282679042864613318⟩,
   ⟨1, 2, 1, 8005422924736699014, 1495375879239432960, 2265573298402507881, -5307371241942888021⟩,
   ⟨1, 4, 3, 2886852265570671552, 1235936108927467584, -1659236060811935760, 894312457649037504⟩,
   ⟨1, 6, 5, 21740427892237932486, 1885363111381989624, -2829464623486210672, -1294009922773668408⟩,
   ⟨1, 8, 7, 1224096245302733880, 282679042864613318, -540253087540155528, 217509218798462976⟩,
   ⟨5, 2, 2, 1083904756624037040, 158640931344637896, 1097134949062113192, -1665547712250284016⟩,
   ⟨7, 2, 2, 29015649438882974868, -1166441736971668080, 3441549324671662512, -3929746038789058752⟩,
   ⟨3, 4, 3, 2966233420199128464, 48065653261267488, 766744271847037176, 844352253496158792⟩,
   ⟨3, 8, 7, 4715046380270699088, -256714284463587720, 789806075179463496, 1439784795417057936⟩,
   ⟨5, 4, 4, 2966233420199128464, 844352253496158792, 48065653261267488, 766744271847037176⟩,
   ⟨5, 6, 5, 2745446997769215432, 2530850848865374728, 1208253789100458408, -1537129881062352192⟩,
   ⟨7, 6, 6, 19523515811670742872, -785193714512978232, 717378140954241888, -1318406883141129936⟩,
   ⟨7, 8, 7, 19522506834182491146, -1318406883141129936, -785193714512978232, 717378140954241888⟩]
def cert9_171 : List Row :=
  [⟨0, 2, 1, 19602519263137770960, -19189582907777650368, 6336739553586097656, 8095851783944132208⟩,
   ⟨0, 8, 7, 20229915637476528165, -2397221224668860148, -1352805009741553368, 2327749339095660480⟩,
   ⟨1, 2, 1, 19602519263137770960, 6336739553586097656, 8096020054196251684, -19189828841223055756⟩,
   ⟨1, 4, 3, 6828596177634735504, 3339218751479164008, -4052037633775082952, 1163077495116633096⟩,
   ⟨1, 6, 5, 175878925760213239746, 15134356576277778840, -22939059646293579776, -10437404827664206392⟩,
   ⟨1, 8, 7, 10229342301121751808, 2967016801713170206, -5239827536258827512, 2979040849383727128⟩,
   ⟨5, 2, 2, 10685326075766518176, 2044752416020674360, 12498535554725840256, -19824930929441774136⟩,
   ⟨7, 2, 2, 175419011607300565650, -10628726691151520952, 15096889378011513072, -22732829803001114472⟩,
   ⟨3, 4, 3, 20359834972775057760, 330030214515617616, 5262945594763544688, 5795458114803236880⟩,
   ⟨3, 8, 7, 32363687557741652112, -1761755492945688240, 5421442628730976848, 9882571423550994168⟩,
   ⟨5, 4, 4, 20359834972775057760, 5795458114803236880, 330030214515617616, 5262945594763544688⟩,
   ⟨5, 6, 5, 17591248173227376648, 34521736089505958920, -6344668173225961568, 17889391410495108504⟩,
   ⟨7, 6, 6, 134008210581964694976, -5389696329323890584, 4924032579443158896, -9049524142949978688⟩,
   ⟨7, 8, 7, 134004260106710182371, -9049524142949978688, -5389696329323890584, 4924032579443158896⟩]
def cert9_172 : List Row :=
  [⟨2, 0, 0, 3448453128673100499, -2100331153095458734, 589399099839457320, 883319087552335537⟩,
   ⟨3, 0, 0, 3718247523055722384, -2042998953354113492, 1125373141398852478, 1550192723833507000⟩,
   ⟨7, 0, 0, 657862202786798520, -487115388413327520, 357347809489489560, 284902668921741780⟩,
   ⟨2, 1, 1, 10536578388774480, 3402607997622960, 4353832887881400, -10314669171538200⟩,
   ⟨2, 6, 5, 4512154083804360, 805448269968720, 1044480111991750, -1997182955126520⟩,
   ⟨3, 4, 3, 11070804282121080, 0, 3131385621000840, 3233228015384640⟩,
   ⟨3, 8, 7, 17399326403303880, -945168888228600, 2913827564886840, 5309383493875440⟩,
   ⟨5, 4, 4, 203238102665706633, 53003362614587217, 12862515739806600, 49239189646761240⟩,
   ⟨5, 6, 5, 3476577736701720, 4134086528512920, -581037660589680, 1931432075945400⟩,
   ⟨7, 6, 6, 72030088142916960, -2893038683969280, 2648821132725120, -4865565059402880⟩,
   ⟨7, 8, 7, 72030088142916960, -4865565059402880, -2893038683969280, 2648821132725120⟩]
def cert9_173 : List Row :=
  [⟨0, 1, 0, 484445578690019772, 191433415381971281, -474976517556244475, 171084521440308672⟩,
   ⟨0, 8, 7, 2175731124746782680, -212753903376899984, -178382213626887024, 347548307459162544⟩,
   ⟨2, 1, 1, 19580523065904528, 6329601320754852, 8086827749746284, -19168112781549396⟩,
   ⟨2, 6, 5, 8391652742530512, 1488263200064172, 1937033328329841, -3705715598553360⟩,
   ⟨3, 4, 3, 301196977674031404, -117154405560071628, 253411177334621544, 141774805787150340⟩,
   ⟨3, 8, 7, 32323403156413824, -1757226428991432, 5415126342402168, 9867962021309028⟩,
   ⟨5, 4, 4, 2681161046486767404, 783144687337951208, 15689521687423500, 567525256385412044⟩,
   ⟨5, 6, 5, 6455117494254240, 7686371386676808, -1081310140643796, 3592153346339628⟩,
   ⟨7, 6, 6, 133848056635490232, -5385241539188028, 4916477054486232, -9037164491955936⟩,
   ⟨7, 8, 7, 133848056635490232, -9037164491955936, -5385241539188028, 4916477054486232⟩]
def cert9_174 : List Row :=
  [⟨1, 0, 0, 32679676462295390220, 13496980843099658520, -31991773225003168500, 10564228286987690700⟩,
   ⟨2, 0, 0, 252268216995076737840, -323545180908920737905, 92060380388421332238, 149952345797886150951⟩,
   ⟨3, 0, 0, 664943291757592234002, -255024102635160483240, 77906109796072824420, 261898036910968380615⟩,
   ⟨7, 0, 0, 14005880818906228560, -6182583753800278440, 2488842457905087900, 3234605051336018745⟩,
   ⟨1, 4, 3, 116181167224144911042, 61429031506937424411, -91523535977405511166, 40968696837120919020⟩,
   ⟨1, 6, 5, 448828068325319711952, 38035494524070545040, -47964626712608258048, -42705545694010907400⟩,
   ⟨1, 8, 7, 14005880818906228560, 3234605051336018745, -6182583753800278440, 2488842457905087900⟩,
   ⟨2, 6, 5, 14005880818906228560, 2488842457905087900, 3234605051336018745, -6182583753800278440⟩,
   ⟨3, 4, 3, 33942256627636082880, 549040782559319820, 8773970793661970820, 9662318965612120500⟩,
   ⟨3, 8, 7, 53953404527375961300, -2937475003965232500, 9037872291344408820, 16475496167694453120⟩,
   ⟨5, 4, 4, 33942256627636082880, 9662318965612120500, 549040782559319820, 8773970793661970820⟩,
   ⟨5, 6, 5, 10769317450900899660, 12833027162777564820, -1805304796112830320, 5996721699003932820⟩,
   ⟨7, 6, 6, 223404053519750005980, -8985468993947467560, 8209060016276033640, -15086871620365434120⟩,
   ⟨7, 8, 7, 223404053519750005980, -15086871620365434120, -8985468993947467560, 8209060016276033640⟩]
def cert9_175 : List Row :=
  [⟨0, 8, 7, 1513280790791254232748, 28564743893782924308, -387460218253879784520, 245707945876028271636⟩,
   ⟨1, 4, 3, 13398386120598607128, 7682010039865649124, -9770598926567519040, 1904362105594872924⟩,
   ⟨1, 6, 5, 510218226885824973516, 43415837267219929512, -66745217451158848888, -30153153909490315704⟩,
   ⟨1, 8, 7, 18211310777018903544, 4204900888343390235, -8038126987273370988, 3234249181711007460⟩,
   ⟨2, 6, 5, 18211310777018903544, 3234249181711007460, 4204900888343390235, -8038126987273370988⟩,
   ⟨3, 4, 3, 44135061910425594108, 714701217776698152, 11408078931853371768, 12563519122948061268⟩,
   ⟨3, 8, 7, 70153804977840579996, -3817771062047678736, 11753455767547397904, 21422942831585078784⟩,
   ⟨5, 4, 4, 1618371664616146427988, 472474444893269504920, 9802262904570284148, 344062264912982972980⟩,
   ⟨5, 6, 5, 136503409169920380588, 163997259430541721718, 51413097668297716528, -55231024487680281240⟩,
   ⟨7, 6, 6, 290476287346509167904, -11684007883020324852, 10671406790564550888, -19613572659998501184⟩,
   ⟨7, 8, 7, 290476287346509167904, -19613572659998501184, -11684007883020324852, 10671406790564550888⟩]
def cert9_176 : List Row :=
  [⟨7, 0, 0, 13914284690432206080, -6141920709636391680, 2471962378854608640, 3213161500331502720⟩,
   ⟨4, 1, 1, 58251822677122314240, 52473008958702640074, -68191955456500068765, -5605452278480710656⟩,
   ⟨5, 2, 2, 11206229450807559168, 1617586729236301824, 8940077995135472640, -12799271872736084736⟩,
   ⟨7, 2, 2, 153517629550909688064, -3949295923475046144, 22911526483539902208, -21153463945585171200⟩,
   ⟨4, 3, 3, 33718034358192248064, 545818643463405312, 8715566647337501952, 9598297832106407424⟩,
   ⟨5, 3, 3, 298277352250640279010, 72577516709094388992, 78220238596991374338, 18024871776215496192⟩,
   ⟨7, 3, 3, 10219782052342646784, -2133017182699603200, 6575536805407105536, 2221742566880508672⟩,
   ⟨4, 6, 5, 53597754500952549888, 16366377868132900608, -2917266240009977856, 8978678871614419968⟩,
   ⟨4, 8, 7, 81994315274276597400, 11742552144642973224, -8998410569646161664, 35552523323555842560⟩,
   ⟨5, 6, 5, 10219782052342646784, 6575536805407105536, 2221742566880508672, -2133017182699603200⟩,
   ⟨7, 6, 6, 221929347389688508362, -8925946424261298432, 8154053004643273728, -14986052776205102592⟩,
   ⟨7, 8, 7, 221929470111699018838, -14986052776205102592, -8925946424261298432, 8154053004643273728⟩]
def cert9_177 : List Row :=
  [⟨0, 1, 0, 1654514223969120433920, 683331047096567950080, -1619671826580924340224, 534827468895675411456⟩,
   ⟨0, 2, 1, 1654514223969120433920, -1619671826580924340224, 534827468895675411456, 683331047096567950080⟩,
   ⟨0, 3, 2, 627962596139840113152, -964927884838684935168, 91869342253006526208, 635636039124516708096⟩,
   ⟨0, 8, 7, 1693886799220408945152, -165681420922874368512, -165684593316335917824, 195330610214514238464⟩,
   ⟨4, 1, 1, 5439810929896297963008, 5072606695470795629850, -6600470241297418581381, -649081219413373883136⟩,
   ⟨5, 2, 2, 547018976968409417472, 78412049189114344704, 379247958152293636224, -519638049001777305600⟩,
   ⟨7, 2, 2, 6151648436766040336128, -177476379812914710528, 902171597382316445184, -838622211560560627200⟩,
   ⟨4, 3, 3, 1718469676153954563840, 27847269805479860736, 444223911633827060736, 489169416686004198144⟩,
   ⟨5, 3, 3, 15691882009802110202610, 3817141191494209522944, 4113686144393110098450, 950937629673252469248⟩,
   ⟨7, 3, 3, 520837213730242945536, -108724268714218020864, 335166541606146362112, 113242860444668258304⟩,
   ⟨4, 6, 5, 2731630631182035238656, 834085688910545111040, -148696426329739352064, 457563639528261826560⟩,
   ⟨4, 8, 7, 5045620565843941803096, -151999595325063630744, 1000036763277651171072, 2229433332144529956864⟩,
   ⟨5, 6, 5, 520837213730242945536, 335166541606146362112, 113242860444668258304, -108724268714218020864⟩,
   ⟨7, 6, 6, 11310909519010010760474, -454883153664632749056, 415605750217190717184, -763801311769920103680⟩,
   ⟨7, 8, 7, 11310817022088458523142, -763801311769920103680, -454883153664632749056, 415605750217190717184⟩]
def cert9_178 : List Row :=
  [⟨1, 0, 0, 142525116094561200, 58865342708366948, -139525552165389260, 46072129216377264⟩,
   ⟨7, 0, 0, 61089171440016720, -26961306451615536, 10854869167510368, 14107177515066636⟩,
   ⟨1, 2, 1, 142525116094561200, 46072129216377264, 58863962164438990, -139523534447340706⟩,
   ⟨1, 6, 5, 899410424136063840, 78822373545355440, -113272195135013200, -58915266498728640⟩,
   ⟨1, 8, 7, 198528815525856816, 38509871128480752, -81685088816355024, 20043892076640432⟩,
   ⟨5, 2, 2, 44943652718764800, 6389814973493952, 25770654940360512, -32779555406838240⟩,
   ⟨7, 2, 2, 780396983751861567, -18856793423307840, 117483685242779856, -108103542898439868⟩,
   ⟨4, 3, 3, 148035598732253232, 2398623204881904, 38265612146313552, 42139134805255488⟩,
   ⟨5, 3, 3, 148035598732253232, 38265612146313552, 42139134805255488, 2398623204881904⟩,
   ⟨7, 3, 3, 44865489844471296, -9364889376290448, 28871411692163040, 9754429353068400⟩,
   ⟨4, 6, 5, 235312024850651187, 71851222194303552, -12808941024847968, 39416502997583712⟩,
   ⟨4, 8, 7, 44865489844471296, 9754429353068400, -9364889376290448, 28871411692163040⟩,
   ⟨5, 6, 5, 45954884904937008, 42886992088916976, 635710550979504, 9008271262326336⟩,
   ⟨7, 6, 6, 974348448272689244, -39188911098905568, 35798596426424832, -65793599436556992⟩,
   ⟨7, 8, 7, 974364769421639962, -65793599436556992, -39188911098905568, 35798596426424832⟩]
def cert9_179 : List Row :=
  [⟨0, 2, 1, 46260689284915194474, -45285529945395161268, 14953558310993305080, 19105710540700117950⟩,
   ⟨0, 3, 2, 28187624681975299464, -54466770383142763030, 5698744201963555974, 34043155199630963904⟩,
   ⟨0, 8, 7, 47361297939124768830, -4633181705508520098, -4631588698337859258, 5461226832818024730⟩,
   ⟨1, 2, 1, 46260689284915194474, 14953558310993305080, 19105710540700117950, -45285529945395161268⟩,
   ⟨1, 6, 5, 254871191010917769750, 28058830052227370550, -188883621510450822, -62516004123629625642⟩,
   ⟨1, 8, 7, 140849769408658525908, 35443335115307076262, -82115632744462090833, 24047797297220441514⟩,
   ⟨5, 2, 2, 14587246312099844922, 2074095336200413680, 8364580154060150727, -10639774543202283402⟩,
   ⟨7, 2, 2, 244943968575152080080, -6001495214747648616, 36806828929911373410, -33891466506884970126⟩,
   ⟨4, 3, 3, 48048760183623454332, 777785751075155130, 12419482154264573850, 13677756961660771518⟩,
   ⟨5, 3, 3, 48048760183623454332, 12419482154264573850, 13677756961660771518, 777785751075155130⟩,
   ⟨7, 3, 3, 14562156449161936692, -3039218730545283594, 9370227478544126964, 3165758908840820754⟩,
   ⟨4, 6, 5, 76376888098051039884, 23321863929550296726, -4158226617575990652, 12793468699468452996⟩,
   ⟨4, 8, 7, 14562156449161936692, 3165758908840820754, -3039218730545283594, 9370227478544126964⟩,
   ⟨5, 6, 5, 15246273378602234430, 18166733424574752402, -2556329774291049834, 8490409618188145032⟩,
   ⟨7, 6, 6, 316248296673114529878, -12718887851990278728, 11619473953158700002, -21354818675218291494⟩,
   ⟨7, 8, 7, 316249255355325736290, -21354818675218291494, -12718887851990278728, 11619473953158700002⟩]
def cert9_180 : List Row :=
  [⟨2, 0, 0, 20800409019977961738, -20362739623757655306, 6724038028650254676, 8590881565529921112⟩,
   ⟨7, 0, 0, 8914949478870265194, -3934750450785293958, 1583987092180132458, 2058698820111792950⟩,
   ⟨2, 1, 1, 20800409019977961738, 6724038028650254676, 8590881565529921112, -20362739623757655306⟩,
   ⟨4, 1, 1, 107229963466465115472, 42967485164334602512, -52256187227233500966, 27242423805470791711⟩,
   ⟨2, 6, 5, 8914949478870265194, 1583987092180132458, 2058698820111792950, -3934750450785293958⟩,
   ⟨4, 3, 3, 114016297007547796680, 6466736293762926090, 27896803526820039387, 30113758260906931491⟩,
   ⟨5, 3, 3, 235762400506480210314, 68499877197308883995, 66647232165849464813, 4079215544459574792⟩,
   ⟨7, 3, 3, 6547944482514740760, -1366862040148964814, 4213422761659942194, 1423652022946572510⟩,
   ⟨4, 6, 5, 34341660788583184764, 10486114225458005862, -1869497987370722982, 5752405934996189742⟩,
   ⟨4, 8, 7, 6547944482514740760, 1423652022946572510, -1366862040148964814, 4213422761659942194⟩,
   ⟨5, 6, 5, 6547944482514740760, 4213422761659942194, 1423652022946572510, -1366862040148964814⟩,
   ⟨7, 6, 6, 142198102973545965528, -5718766134206738340, 5224800534956978430, -9602227202622465138⟩,
   ⟨7, 8, 7, 142198511111867208768, -9602227202622465138, -5718766134206738340, 5224800534956978430⟩]
def cert9_181 : List Row :=
  [⟨0, 1, 0, 5055150233638202544, 2087851513378764672, -4948694131470244848, 1634057893439870976⟩,
   ⟨0, 3, 2, 1594028668031187696, -1162578530383001424, 226760152585405824, 913954749275850408⟩,
   ⟨0, 8, 7, 5175454284055650672, -506264090207375280, -506099233680595632, 596976394067876592⟩,
   ⟨2, 1, 1, 5055150233638202544, 1634057893439870976, 2087851513378764672, -4948694131470244848⟩,
   ⟨4, 1, 1, 36630552501706598664, 14880746850984024222, -15669737123414340009, 5476647158482067568⟩,
   ⟨2, 6, 5, 2166771152662456032, 384929686497554352, 500347286425924476, -956373925980432960⟩,
   ⟨4, 3, 3, 20814764464132509024, 1116923575997962656, 5115951381421121472, 5529752911110038688⟩,
   ⟨5, 3, 3, 57645783074361340386, 14651240367639269940, 17463233016270963222, -1065426518445170112⟩,
   ⟨7, 3, 3, 1591432177734408240, -332134383796372080, 1024099047888097104, 345972924472323456⟩,
   ⟨4, 6, 5, 8345985310614764736, 2548455226289036064, -454385801936404800, 1397980922730727104⟩,
   ⟨4, 8, 7, 1591432177734408240, 345972924472323456, -332134383796372080, 1024099047888097104⟩,
   ⟨5, 6, 5, 1591432177734408240, 1024099047888097104, 345972924472323456, -332134383796372080⟩,
   ⟨7, 6, 6, 34557824760906381266, -1389771431351203824, 1269776486921467536, -2333595654230536080⟩,
   ⟨7, 8, 7, 34557972234546589694, -2333595654230536080, -1389771431351203824, 1269776486921467536⟩]
def cert9_182 : List Row :=
  [⟨1, 0, 0, 559821190464503485224, 231203977391820847512, -548015025236910470064, 180958213930894710240⟩,
   ⟨2, 0, 0, 559821190464503485224, -548018932046382162231, 180958213930894710240, 231206650471985689521⟩,
   ⟨7, 0, 0, 239947248333540872712, -105900257298126373152, 42627570025291594560, 55407134421354299318⟩,
   ⟨1, 6, 5, 4688868382209516174768, 497488817236344256512, -46050360195333880348, -1092926562753880852086⟩,
   ⟨1, 8, 7, 679826158432763106576, 185452566799982847722, -303951290974456634544, 187540412243623559400⟩,
   ⟨2, 6, 5, 239947248333540872712, 42627570025291594560, 55407134421354299318, -105900257298126373152⟩,
   ⟨4, 3, 3, 4239220476448253266152, -13874856125879224896, 991200009867375941089, 1254340939077432505249⟩,
   ⟨5, 3, 3, 581448413492041132464, 150283080206812327488, 165511625150630266704, 9424036314414955464⟩,
   ⟨7, 3, 3, 176235747839857504176, -36776727080643728640, 113401873787871315528, 38310302063650809024⟩,
   ⟨4, 6, 5, 924262907848304263008, 282219588608621703984, -50317249323971646912, 154816254320228573184⟩,
   ⟨4, 8, 7, 176235747839857504176, 38310302063650809024, -36776727080643728640, 113401873787871315528⟩,
   ⟨5, 6, 5, 176235747839857504176, 113401873787871315528, 38310302063650809024, -36776727080643728640⟩,
   ⟨7, 6, 6, 3827036370094169098272, -153918961179557787024, 140608293480483892056, -258419195344500563688⟩,
   ⟨7, 8, 7, 3827036370094169098272, -258419195344500563688, -153918961179557787024, 140608293480483892056⟩]
def cert9_183 : List Row :=
  [⟨0, 3, 2, 6382471509678559680, -9807559831236625920, 934171312879284480, 6460441137281728800⟩,
   ⟨0, 8, 7, 17354648097024638400, -2056604635320132480, -1160280417123938880, 1997193841328125440⟩,
   ⟨1, 6, 5, 128394460448162640606, 16040117907415990080, 9767993043960128988, -45607507584195237198⟩,
   ⟨1, 8, 7, 47118810970057801660, 13271484473325014235, -28516713179464702180, 11021115270182592960⟩,
   ⟨2, 6, 5, 7207614870922065600, 1280458954722467520, 1664328201106771200, -3181014384373425600⟩,
   ⟨4, 3, 3, 120785851591261009370, 7114073844234551040, 29459228636587780800, 31768384624844550970⟩,
   ⟨5, 3, 3, 17466153956652139200, 4514748360917921280, 4971787716478080960, 283100988054265920⟩,
   ⟨7, 3, 3, 5293430947316635200, -1104527487310188480, 3406504011620149440, 1150665056764755840⟩,
   ⟨4, 6, 5, 27763720093251838080, 8477542716679713600, -1511523874950566400, 4650450263288121600⟩,
   ⟨4, 8, 7, 5916005330236848000, 1834863934087800000, -2235692485531391040, 3610931420937234240⟩,
   ⟨5, 6, 5, 5865208216406542080, 7382307384338483520, -1081687639734313920, 3500664515305594560⟩,
   ⟨7, 6, 6, 114958824413965741440, -4623776312553699840, 4223682668604548160, -7762666261067847360⟩,
   ⟨7, 8, 7, 114951995336166752946, -7762666261067847360, -4623776312553699840, 4223682668604548160⟩]
def cert9_184 : List Row :=
  [⟨3, 0, 0, 117422743044530, -85625481871930, 16580000468570, 67362704269875⟩,
   ⟨7, 0, 0, 90019243938817620, -15148669469214820, 663200018742800, 10302715247580105⟩,
   ⟨4, 1, 1, 141270688923980, 143025732560130, -217129869150040, 20668219762190⟩,
   ⟨5, 2, 2, 117422743044530, 16580000468570, 67362704269875, -85625481871930⟩,
   ⟨7, 2, 2, 56881185176643933, -19718880492987621, 6787806767173740, 3927553334815222⟩,
   ⟨3, 8, 7, 614595633807540, -33387124231230, 102967013385390, 187603840918340⟩,
   ⟨4, 6, 5, 59474813439233031, 16420154607065701, -2209001158319340, 9641578700588136⟩,
   ⟨4, 8, 7, 14559511644345360, 9101719676396065, -12857275921620715, 13817726965847420⟩,
   ⟨5, 6, 5, 117195619750440, 75404933637880, 25516808344720, -24529315761720⟩,
   ⟨7, 6, 6, 2544462263690270, -102432605634590, 93542350980210, -171932333626130⟩,
   ⟨7, 8, 7, 2544462263690270, -171932333626130, -102432605634590, 93542350980210⟩]
def cert9_185 : List Row :=
  [⟨0, 1, 0, 567693305421046620816, 146439933690948813647, -347819079667738719713, 97632999177627439680⟩,
   ⟨0, 2, 1, 15219220640598466800, -14898632592759872880, 4920329603783637120, 6285213043151380800⟩,
   ⟨0, 8, 7, 15581624520763833840, -1523871810210003760, -1524535553580270000, 1796338463704295280⟩,
   ⟨4, 1, 1, 203404404721853097840, 272393556784678532394, -419241901448240058089, 6908323965652309200⟩,
   ⟨5, 2, 2, 4798366759497215520, 682991928003960960, 2751450088440817680, -3500333631020299920⟩,
   ⟨7, 2, 2, 175548896369337946224, -10380780375121427040, 14959614014903083680, -22955551911958875616⟩,
   ⟨3, 8, 7, 25127830575696747360, -1367726182354870800, 4209562944013608720, 7673205231962867520⟩,
   ⟨4, 6, 5, 156746647476909040320, 60645153158249666160, -27326646425546233920, 18696596559753087360⟩,
   ⟨4, 8, 7, 365103546952776530976, -21215009417987698296, 89313390870946537680, 154012658877905699028⟩,
   ⟨5, 6, 5, 5016157552865825520, 5976179370034658400, -840861845701416000, 2792949134159054640⟩,
   ⟨7, 6, 6, 104043017808052369200, -4185067885371209760, 3822166197678143040, -7025059830897884160⟩,
   ⟨7, 8, 7, 104043017808052369200, -7025059830897884160, -4185067885371209760, 3822166197678143040⟩]
def cert9_186 : List Row :=
  [⟨1, 0, 0, 51587849357002358400, 21305896862413713316, -50501229761887391068, 16676341430139431040⟩,
   ⟨3, 0, 0, 16267342774055493120, -11864819504321784000, 2313157493606799840, 9327694907876567040⟩,
   ⟨7, 0, 0, 22111007534801945760, -9760019816644537440, 3927930489560837760, 5105891634657934120⟩,
   ⟨1, 2, 1, 51587849357002358400, 16676341430139431040, 21306064590511614810, -50501474902953554790⟩,
   ⟨1, 6, 5, 427294656030238919496, 36902482516856436480, -55674724278189512224, -25392642978192409920⟩,
   ⟨1, 8, 7, 52496520899528465760, 16505443013701842200, -30968143525751752320, 16726501642678027200⟩,
   ⟨5, 2, 2, 16267342774055493120, 2313157493606799840, 9327694907876567040, -11864819504321784000⟩,
   ⟨7, 2, 2, 383252513544139646463, -8997970433846634240, 57248236418088555840, -53371299333917282252⟩,
   ⟨3, 8, 7, 85172040890536279680, -4635961181932560480, 14268083805068052960, 26008070201262108960⟩,
   ⟨4, 6, 5, 85172834571927777591, 26008070201262108960, -4635961181932560480, 14268083805068052960⟩,
   ⟨4, 8, 7, 16450620473715748320, 3761848180486556160, -3771662135113672800, 10520139960498648480⟩,
   ⟨5, 6, 5, 16240333428842402880, 10450687358522130720, 3530758907001886560, -3389672824242825120⟩,
   ⟨7, 6, 6, 352670666642038224480, -14183764714759960320, 12957871168761742080, -23814525522170423040⟩,
   ⟨7, 8, 7, 352676514544208129786, -23814525522170423040, -14183764714759960320, 12957871168761742080⟩]
def cert9_187 : List Row :=
  [⟨0, 2, 1, 4612911113216471921856, -4515728997067248496536, 1491205582245306115188, 1905110466406004481624⟩,
   ⟨0, 8, 7, 4760663923139643092574, -564119045647158835548, -318361413829585628502, 547819188070807604952⟩,
   ⟨1, 2, 1, 4612911113216471921856, 1491205582245306115188, 1905252002949437421175, -4515935858169188946649⟩,
   ⟨1, 6, 5, 37226340517752745824192, 3219067614002147053146, -3794552389281381923858, -3794601701863659116430⟩,
   ⟨1, 8, 7, 11663018388624512835744, 2203401576440519950313, -4801876339062184137756, 1034809570107471658500⟩,
   ⟨5, 2, 2, 1592886870438475069458, 229817708004737618766, 1271965018700244076299, -1821444810270907940118⟩,
   ⟨7, 2, 2, 32391210437966573202828, -711948984233940501048, 4935231798444729615834, -4520066522874641796070⟩,
   ⟨3, 8, 7, 7616018469109233585402, -414643695570019948032, 1275689948196734166096, 2325532046074565003676⟩,
   ⟨4, 6, 5, 7616018469109233585402, 2325532046074565003676, -414643695570019948032, 1275689948196734166096⟩,
   ⟨4, 8, 7, 1622941339692031202844, 503359543629592830180, -613327133030654506464, 990537717195047653632⟩,
   ⟨5, 6, 5, 3181454535714762431124, 5814676427421804235470, -1040033263780483026822, 2979351727500729270690⟩,
   ⟨7, 6, 6, 31535236756659485874024, -1268226615747365700426, 1158755332529536773174, -2129548111840297762614⟩,
   ⟨7, 8, 7, 31534931751577120020336, -2129548111840297762614, -1268226615747365700426, 1158755332529536773174⟩]
def cert9_188 : List Row :=
  [⟨2, 0, 0, 1605785463716720346522, -1121243667368623156447, 279211622263069011516, 506307512890450134163⟩,
   ⟨3, 0, 0, 385108405593477297732, -976085245661190468804, 110612961872118109404, 579711876405669419958⟩,
   ⟨7, 0, 0, 21276324823014008748, -9388280648450395692, 3777980140221487200, 4911898901751853011⟩,
   ⟨2, 1, 1, 231766488335454168096, 83594107235967440112, 135839067971728098549, -293526005125376717067⟩,
   ⟨4, 1, 1, 17296852408647375564, 8457809933612512746, -10263512714268373560, 2946824509372760016⟩,
   ⟨2, 6, 5, 21276324823014008748, 3777980140221487200, 4911898901751853011, -9388280648450395692⟩,
   ⟨3, 8, 7, 81963279142105164804, -4464313199028390708, 13728513127187198340, 25029118428967352700⟩,
   ⟨4, 6, 5, 1505471134969317807522, 478385050284281846252, -65220530487356940696, 280136038005942826152⟩,
   ⟨4, 8, 7, 1732317585539579035074, 101278354789883345382, 63797491301206847184, 713225980771713461052⟩,
   ⟨5, 6, 5, 15628244513382885384, 10055723806556191764, 3397444459431062040, -3261656187724550616⟩,
   ⟨7, 6, 6, 339375955996096195176, -13651101573333640416, 12470932539054928224, -22919746184010355680⟩,
   ⟨7, 8, 7, 339375955996096195176, -22919746184010355680, -13651101573333640416, 12470932539054928224⟩]
def cert9_189 : List Row :=
  [⟨0, 1, 0, 1124566963781229553494, 295090830362310324485, -702513217734286891673, 200114924156716989420⟩,
   ⟨0, 8, 7, 29187013830601685058, -2855660916127939634, -2853513362283856272, 3365997802349204022⟩,
   ⟨2, 1, 1, 28506434494194903246, 9216520170135213936, 11773547797408633236, -27907852668198577074⟩,
   ⟨4, 1, 1, 336579280857317788290, 419486404559394869151, -606732378531125462616, -33126994205824078560⟩,
   ⟨2, 6, 5, 12217629051157890360, 2172934025877074460, 2822080983293181610, -5391336309487458330⟩,
   ⟨3, 8, 7, 47066570975601537360, -2562422200326738750, 7882613611075713510, 14370063699432350910⟩,
   ⟨4, 6, 5, 847044574309641856512, 330331070564041068522, -149291879822411195311, 101446744084254405447⟩,
   ⟨4, 8, 7, 1275518909938485900324, 177448444505372018972, -136370059563628774884, 516492269678948231270⟩,
   ⟨5, 6, 5, 9396914693038216344, 11196760046547717642, -1574708710795576356, 5231441164187069832⟩,
   ⟨7, 6, 6, 194883482992529919588, -7838961995239559184, 7160725444844504676, -13160600420878130220⟩,
   ⟨7, 8, 7, 194883482992529919588, -13160600420878130220, -7838961995239559184, 7160725444844504676⟩]
def cert9_190 : List Row :=
  [⟨1, 0, 0, 704735528728817040, 203884916593259980, -478018873782357700, 136308034597491120⟩,
   ⟨2, 0, 0, 273386679020276640, -267619948827656880, 88376103464179440, 112903127061532080⟩,
   ⟨3, 0, 0, 1600492389651027600, -628295260127698020, 191188297655540640, 636931758570144960⟩,
   ⟨7, 0, 0, 117171223936013520, -51720762774342480, 20819308780037040, 27059107782073640⟩,
   ⟨1, 6, 5, 2914876296614637810, 249073939032238320, -380893416280417560, -172526696386327920⟩,
   ⟨1, 8, 7, 980254228265741520, 95139274972561820, -159760260280617360, -31620689831246880⟩,
   ⟨2, 6, 5, 117171223936013520, 20819308780037040, 27059107782073640, -51720762774342480⟩,
   ⟨3, 8, 7, 451359018172018320, -24569609929803120, 75608156358811440, 137823567253903440⟩,
   ⟨4, 6, 5, 1774209686974915821, 566436752082648720, -94489608078181680, 316464523754062320⟩,
   ⟨4, 8, 7, 86064273988296240, 18706274302563120, -17955208929359520, 55381159444490880⟩,
   ⟨5, 6, 5, 86064273988296240, 55381159444490880, 18706274302563120, -17955208929359520⟩,
   ⟨7, 6, 6, 1869090032710430233, -75160144960380480, 68668674574924320, -126200202389046240⟩,
   ⟨7, 8, 7, 1868923384130361992, -126200202389046240, -75160144960380480, 68668674574924320⟩]
def cert9_191 : List Row :=
  [⟨0, 8, 7, 65459685090575559, -6402496729272343, -6403089649118547, 7548610791984675⟩,
   ⟨1, 6, 5, 211628805486132006, 31884709419504753, 10124254603894851, -64264358680628295⟩,
   ⟨1, 8, 7, 888312015196514244, 209645288834454910, -317528576431479033, 198474859590797322⟩,
   ⟨2, 6, 5, 27405348211395084, 4868464857181044, 6328381748496843, -12096454242330906⟩,
   ⟨3, 8, 7, 105562263578467752, -5746282689486066, 17682700889798910, 32233346289072705⟩,
   ⟨4, 6, 5, 888258841651186047, 338563860914377398, -154623564482579283, 102553697866696443⟩,
   ⟨4, 8, 7, 31869145273541898, -8637694988185494, 25599907279703904, 51131332317171246⟩,
   ⟨5, 6, 5, 20127553559164086, 12952482270287931, 4374878419559025, -4199206580778279⟩,
   ⟨7, 6, 6, 437102544656407035, -17578146450448437, 16060419874127748, -29515846403958222⟩,
   ⟨7, 8, 7, 437100362391627249, -29515846403958222, -17578146450448437, 16060419874127748⟩]
def cert9_192 : List Row :=
  [⟨7, 0, 0, 27405348211395084, -12096454242330906, 4868464857181044, 6328381748496843⟩,
   ⟨6, 1, 1, 65459685090575559, 7548610791984675, -6402496729272343, -6403089649118547⟩,
   ⟨6, 2, 2, 888312015196514244, 198474859590797322, 209645288834454910, -317528576431479033⟩,
   ⟨7, 2, 2, 211628805486132006, -64264358680628295, 31884709419504753, 10124254603894851⟩,
   ⟨7, 3, 3, 20127553559164086, -4199206580778279, 12952482270287931, 4374878419559025⟩,
   ⟨6, 4, 4, 105562263578467752, 32233346289072705, -5746282689486066, 17682700889798910⟩,
   ⟨6, 5, 5, 31869145273541898, 51131332317171246, -8637694988185494, 25599907279703904⟩,
   ⟨7, 5, 5, 888258841651186047, 102553697866696443, 338563860914377398, -154623564482579283⟩,
   ⟨6, 8, 7, 437100362391627249, 16060419874127748, -29515846403958222, -17578146450448437⟩,
   ⟨7, 8, 7, 437102544656407035, -29515846403958222, -17578146450448437, 16060419874127748⟩]
def cert9_193 : List Row :=
  [⟨0, 1, 0, 4612911113216471921856, 1905110466406004481624, -4515728997067248496536, 1491205582245306115188⟩,
   ⟨0, 2, 1, 4612911113216471921856, -4515935858169188946649, 1491205582245306115188, 1905252002949437421175⟩,
   ⟨0, 3, 2, 1592886870438475069458, -1821444810270907940118, 229817708004737618766, 1271965018700244076299⟩,
   ⟨0, 8, 7, 32391210437966573202828, -4520066522874641796070, -711948984233940501048, 4935231798444729615834⟩,
   ⟨6, 1, 1, 4760663923139643092574, 547819188070807604952, -564119045647158835548, -318361413829585628502⟩,
   ⟨6, 2, 2, 11663018388624512835744, 1034809570107471658500, 2203401576440519950313, -4801876339062184137756⟩,
   ⟨7, 2, 2, 37226340517752745824192, -3794601701863659116430, 3219067614002147053146, -3794552389281381923858⟩,
   ⟨7, 3, 3, 3181454535714762431124, 2979351727500729270690, 5814676427421804235470, -1040033263780483026822⟩,
   ⟨6, 4, 4, 7616018469109233585402, 2325532046074565003676, -414643695570019948032, 1275689948196734166096⟩,
   ⟨6, 5, 5, 1622941339692031202844, 990537717195047653632, 503359543629592830180, -613327133030654506464⟩,
   ⟨7, 5, 5, 7616018469109233585402, 1275689948196734166096, 2325532046074565003676, -414643695570019948032⟩,
   ⟨6, 8, 7, 31534931751577120020336, 1158755332529536773174, -2129548111840297762614, -1268226615747365700426⟩,
   ⟨7, 8, 7, 31535236756659485874024, -2129548111840297762614, -1268226615747365700426, 1158755332529536773174⟩]
def cert9_194 : List Row :=
  [⟨1, 0, 0, 273386679020276640, 112903127061532080, -267619948827656880, 88376103464179440⟩,
   ⟨7, 0, 0, 117171223936013520, -51720762774342480, 20819308780037040, 27059107782073640⟩,
   ⟨1, 2, 1, 704735528728817040, 136308034597491120, 203884916593259980, -478018873782357700⟩,
   ⟨1, 4, 3, 1600492389651027600, 636931758570144960, -628295260127698020, 191188297655540640⟩,
   ⟨1, 8, 7, 117171223936013520, 27059107782073640, -51720762774342480, 20819308780037040⟩,
   ⟨6, 2, 2, 980254228265741520, -31620689831246880, 95139274972561820, -159760260280617360⟩,
   ⟨7, 2, 2, 2914876296614637810, -172526696386327920, 249073939032238320, -380893416280417560⟩,
   ⟨7, 3, 3, 86064273988296240, -17955208929359520, 55381159444490880, 18706274302563120⟩,
   ⟨6, 4, 4, 451359018172018320, 137823567253903440, -24569609929803120, 75608156358811440⟩,
   ⟨6, 5, 5, 86064273988296240, 55381159444490880, 18706274302563120, -17955208929359520⟩,
   ⟨7, 5, 5, 1774209686974915821, 316464523754062320, 566436752082648720, -94489608078181680⟩,
   ⟨6, 8, 7, 1868923384130361992, 68668674574924320, -126200202389046240, -75160144960380480⟩,
   ⟨7, 8, 7, 1869090032710430233, -126200202389046240, -75160144960380480, 68668674574924320⟩]
def cert9_195 : List Row :=
  [⟨0, 2, 1, 51587849357002358400, -50501474902953554790, 16676341430139431040, 21306064590511614810⟩,
   ⟨0, 3, 2, 16267342774055493120, -11864819504321784000, 2313157493606799840, 9327694907876567040⟩,
   ⟨0, 8, 7, 383252513544139646463, -53371299333917282252, -8997970433846634240, 57248236418088555840⟩,
   ⟨1, 2, 1, 51587849357002358400, 16676341430139431040, 21305896862413713316, -50501229761887391068⟩,
   ⟨1, 4, 3, 16267342774055493120, 9327694907876567040, -11864819504321784000, 2313157493606799840⟩,
   ⟨1, 8, 7, 22111007534801945760, 5105891634657934120, -9760019816644537440, 3927930489560837760⟩,
   ⟨6, 2, 2, 52496520899528465760, 16726501642678027200, 16505443013701842200, -30968143525751752320⟩,
   ⟨7, 2, 2, 427294656030238919496, -25392642978192409920, 36902482516856436480, -55674724278189512224⟩,
   ⟨7, 3, 3, 16240333428842402880, -3389672824242825120, 10450687358522130720, 3530758907001886560⟩,
   ⟨6, 4, 4, 85172040890536279680, 26008070201262108960, -4635961181932560480, 14268083805068052960⟩,
   ⟨6, 5, 5, 16450620473715748320, 10520139960498648480, 3761848180486556160, -3771662135113672800⟩,
   ⟨7, 5, 5, 85172834571927777591, 14268083805068052960, 26008070201262108960, -4635961181932560480⟩,
   ⟨6, 8, 7, 352676514544208129786, 12957871168761742080, -23814525522170423040, -14183764714759960320⟩,
   ⟨7, 8, 7, 352670666642038224480, -23814525522170423040, -14183764714759960320, 12957871168761742080⟩]
def cert9_196 : List Row :=
  [⟨2, 0, 0, 28506434494194903246, -27907852668198577074, 9216520170135213936, 11773547797408633236⟩,
   ⟨7, 0, 0, 12217629051157890360, -5391336309487458330, 2172934025877074460, 2822080983293181610⟩,
   ⟨2, 1, 1, 1124566963781229553494, 200114924156716989420, 295090830362310324485, -702513217734286891673⟩,
   ⟨6, 1, 1, 29187013830601685058, 3365997802349204022, -2855660916127939634, -2853513362283856272⟩,
   ⟨2, 5, 4, 336579280857317788290, -33126994205824078560, 419486404559394869151, -606732378531125462616⟩,
   ⟨7, 3, 3, 9396914693038216344, 5231441164187069832, 11196760046547717642, -1574708710795576356⟩,
   ⟨6, 4, 4, 47066570975601537360, 14370063699432350910, -2562422200326738750, 7882613611075713510⟩,
   ⟨6, 5, 5, 1275518909938485900324, 516492269678948231270, 177448444505372018972, -136370059563628774884⟩,
   ⟨7, 5, 5, 847044574309641856512, 101446744084254405447, 330331070564041068522, -149291879822411195311⟩,
   ⟨6, 8, 7, 194883482992529919588, 7160725444844504676, -13160600420878130220, -7838961995239559184⟩,
   ⟨7, 8, 7, 194883482992529919588, -13160600420878130220, -7838961995239559184, 7160725444844504676⟩]
def cert9_197 : List Row :=
  [⟨0, 1, 0, 15219220640598466800, 6285213043151380800, -14898632592759872880, 4920329603783637120⟩,
   ⟨0, 3, 2, 4798366759497215520, -3500333631020299920, 682991928003960960, 2751450088440817680⟩,
   ⟨0, 8, 7, 175548896369337946224, -22955551911958875616, -10380780375121427040, 14959614014903083680⟩,
   ⟨2, 1, 1, 567693305421046620816, 97632999177627439680, 146439933690948813647, -347819079667738719713⟩,
   ⟨6, 1, 1, 15581624520763833840, 1796338463704295280, -1523871810210003760, -1524535553580270000⟩,
   ⟨2, 5, 4, 203404404721853097840, 6908323965652309200, 272393556784678532394, -419241901448240058089⟩,
   ⟨7, 3, 3, 5016157552865825520, 2792949134159054640, 5976179370034658400, -840861845701416000⟩,
   ⟨6, 4, 4, 25127830575696747360, 7673205231962867520, -1367726182354870800, 4209562944013608720⟩,
   ⟨6, 5, 5, 365103546952776530976, 154012658877905699028, -21215009417987698296, 89313390870946537680⟩,
   ⟨7, 5, 5, 156746647476909040320, 18696596559753087360, 60645153158249666160, -27326646425546233920⟩,
   ⟨6, 8, 7, 104043017808052369200, 3822166197678143040, -7025059830897884160, -4185067885371209760⟩,
   ⟨7, 8, 7, 104043017808052369200, -7025059830897884160, -4185067885371209760, 3822166197678143040⟩]
def cert9_198 : List Row :=
  [⟨1, 0, 0, 1605785463716720346522, 506307512890450134163, -1121243667368623156447, 279211622263069011516⟩,
   ⟨2, 0, 0, 231766488335454168096, -293526005125376717067, 83594107235967440112, 135839067971728098549⟩,
   ⟨7, 0, 0, 21276324823014008748, -9388280648450395692, 3777980140221487200, 4911898901751853011⟩,
   ⟨1, 4, 3, 385108405593477297732, 579711876405669419958, -976085245661190468804, 110612961872118109404⟩,
   ⟨1, 8, 7, 21276324823014008748, 4911898901751853011, -9388280648450395692, 3777980140221487200⟩,
   ⟨2, 5, 4, 17296852408647375564, 2946824509372760016, 8457809933612512746, -10263512714268373560⟩,
   ⟨7, 3, 3, 15628244513382885384, -3261656187724550616, 10055723806556191764, 3397444459431062040⟩,
   ⟨6, 4, 4, 81963279142105164804, 25029118428967352700, -4464313199028390708, 13728513127187198340⟩,
   ⟨6, 5, 5, 1732317585539579035074, 713225980771713461052, 101278354789883345382, 63797491301206847184⟩,
   ⟨7, 5, 5, 1505471134969317807522, 280136038005942826152, 478385050284281846252, -65220530487356940696⟩,
   ⟨6, 8, 7, 339375955996096195176, 12470932539054928224, -22919746184010355680, -13651101573333640416⟩,
   ⟨7, 8, 7, 339375955996096195176, -22919746184010355680, -13651101573333640416, 12470932539054928224⟩]
def cert9_199 : List Row :=
  [⟨0, 3, 2, 117422743044530, -85625481871930, 16580000468570, 67362704269875⟩,
   ⟨0, 8, 7, 56881185176643933, 3927553334815222, -19718880492987621, 6787806767173740⟩,
   ⟨1, 4, 3, 117422743044530, 67362704269875, -85625481871930, 16580000468570⟩,
   ⟨1, 8, 7, 90019243938817620, 10302715247580105, -15148669469214820, 663200018742800⟩,
   ⟨2, 5, 4, 141270688923980, 20668219762190, 143025732560130, -217129869150040⟩,
   ⟨7, 3, 3, 117195619750440, -24529315761720, 75404933637880, 25516808344720⟩,
   ⟨6, 4, 4, 614595633807540, 187603840918340, -33387124231230, 102967013385390⟩,
   ⟨6, 5, 5, 14559511644345360, 13817726965847420, 9101719676396065, -12857275921620715⟩,
   ⟨7, 5, 5, 59474813439233031, 9641578700588136, 16420154607065701, -2209001158319340⟩,
   ⟨6, 8, 7, 2544462263690270, 93542350980210, -171932333626130, -102432605634590⟩,
   ⟨7, 8, 7, 2544462263690270, -171932333626130, -102432605634590, 93542350980210⟩]
def cert9_200 : List Row :=
  [⟨3, 0, 0, 67100646047382948, -48945683544244872, 9536421538089600, 38480002748324382⟩,
   ⟨7, 0, 0, 91215872011827024, -40255619417660724, 16199996087829708, 21060590940524751⟩,
   ⟨6, 1, 1, 217871470564579524, 25128470752866096, -21307090407960192, -21313902137630256⟩,
   ⟨6, 2, 2, 3381415083665904516, 629034285179312628, 722776856965256237, -1073367887010303594⟩,
   ⟨7, 2, 2, 924627591279322392, -228599944794930324, 141329767194487872, 9930366570674968⟩,
   ⟨3, 4, 3, 221030410199071704, 3576158076783600, 57135085540079316, 62920169084000844⟩,
   ⟨3, 5, 4, 221030410199071704, 57135085540079316, 62920169084000844, 3576158076783600⟩,
   ⟨3, 8, 7, 351345610517066088, -19120525183869648, 58859354699061840, 107284742303508000⟩,
   ⟨6, 4, 4, 351345610517066088, 107284742303508000, -19120525183869648, 58859354699061840⟩,
   ⟨6, 5, 5, 146050295855842224, 266519140935759096, -47641163271887724, 136525794844675236⟩,
   ⟨7, 5, 5, 3037970253054951060, 350577868395769398, 1157821811978900398, -528935865401248334⟩,
   ⟨6, 8, 7, 1454793026162491092, 53453345653409724, -98237062369245492, -58505946136179696⟩,
   ⟨7, 8, 7, 1454787501447786044, -98237062369245492, -58505946136179696, 53453345653409724⟩]
def cert9_201 : List Row :=
  [⟨0, 1, 0, 24763786325250092820, 10227819486153183812, -24242291709488604056, 8004786305099272290⟩,
   ⟨0, 2, 1, 24763786325250092820, -24242004534561515730, 8004786305099272290, 10227622998045176010⟩,
   ⟨0, 8, 7, 180163277673964454730, -25164570066769391170, -3910546033886312100, 27489898963858446990⟩,
   ⟨6, 1, 1, 25557165117139419540, 2940234755737575870, -3028996154667834690, -1708469102988947880⟩,
   ⟨6, 2, 2, 106289718723460420260, 4638561232125665880, 16689338416278473809, -35394768055626468024⟩,
   ⟨7, 2, 2, 230339753425795818840, -51904779458856616248, 24075214674902964090, -3538858471651229878⟩,
   ⟨3, 4, 3, 39111095131419153150, -6974746225856595270, 20902826465856863640, 14633556268015493550⟩,
   ⟨3, 5, 4, 26015837231200436550, 7350023410088336460, 7598297269926726930, 0⟩,
   ⟨3, 8, 7, 40886054786569280400, -2225743059632699250, 6848659455955734690, 12484446387144831540⟩,
   ⟨6, 4, 4, 40886054786569280400, 12484446387144831540, -2225743059632699250, 6848659455955734690⟩,
   ⟨6, 5, 5, 8712516250136910330, 5316990255871936740, 2702397511676879730, -3292972769745188460⟩,
   ⟨7, 5, 5, 40886054786569280400, 6848659455955734690, 12484446387144831540, -2225743059632699250⟩,
   ⟨6, 8, 7, 169292834511941121030, 6220167005567375640, -11431867137678025920, -6809083324709250060⟩,
   ⟨7, 8, 7, 169292834511941121030, -11431867137678025920, -6809083324709250060, 6220167005567375640⟩]
def cert9_202 : List Row :=
  [⟨1, 0, 0, 4510862935691343000, 1863063734712133800, -4415820442718916000, 1458049321677001900⟩,
   ⟨3, 0, 0, 1422469311487324100, -1037425365599030100, 202269920941319000, 815604162595201350⟩,
   ⟨7, 0, 0, 1933261786539136900, -853432847152408600, 343615166900313000, 446516942945459925⟩,
   ⟨1, 2, 1, 9985797928302996800, 2066564975400464000, 3017733827471886600, -7086270796544185400⟩,
   ⟨1, 4, 3, 28992590631888891700, 11523140878543411558, -11348789826641007048, 3454916468897686100⟩,
   ⟨1, 8, 7, 1933261786539136900, 446516942945459925, -853432847152408600, 343615166900313000⟩,
   ⟨6, 2, 2, 24927940015768097000, -935559309028582700, 2332379332348347975, -3869204258777496100⟩,
   ⟨7, 2, 2, 53474905416221014880, -3160772138083021000, 4552535413379253300, -6994577841182166620⟩,
   ⟨3, 4, 3, 4685107506140792500, 75790295678012300, 1210938839948691700, 1333710006734813400⟩,
   ⟨3, 5, 4, 4685107506140792500, 1210938839948691700, 1333710006734813400, 75790295678012300⟩,
   ⟨3, 8, 7, 7447432269839408000, -405514636682355200, 1247507980155729600, 2274196267740227600⟩,
   ⟨6, 4, 4, 7447432269839408000, 2274196267740227600, -405514636682355200, 1247507980155729600⟩,
   ⟨6, 5, 5, 1420032324488031100, 913626426034945700, 308681488045230300, -296337619114028800⟩,
   ⟨7, 5, 5, 29157963924711614300, 4143676219717176423, 10459305015675318078, -3671277630194121183⟩,
   ⟨6, 8, 7, 30836884150102194780, 1133094512371275300, -2082405390895868500, -1240182683940207700⟩,
   ⟨7, 8, 7, 30836902392953834100, -2082405390895868500, -1240182683940207700, 1133094512371275300⟩]
def cert9_203 : List Row :=
  [⟨0, 2, 1, 3711506215750391517228, -3633320793892144761377, 1199727892440036595944, 1532891020819318485755⟩,
   ⟨0, 8, 7, 28512986475804269485956, -3713011114306496473472, -1016899864518885382728, 4368422879903251328544⟩,
   ⟨1, 2, 1, 3711506215750391517228, 1199727892440036595944, 1532933508836087659224, -3633382891762807399524⟩,
   ⟨1, 4, 3, 1170391125548433431412, 671113537533100719918, -853683708387148439724, 166457787832466574444⟩,
   ⟨1, 8, 7, 1590830757133066629180, 367371419283938523069, -702137426378038169904, 282670284303623861568⟩,
   ⟨6, 2, 2, 10560803805369368072508, 378460501060184470620, 1579894747572048980212, -3252815330097148668468⟩,
   ⟨7, 2, 2, 34815687704887449972360, -3180689024755914368928, 5410872072444382872300, -3222797338606908779188⟩,
   ⟨3, 4, 3, 3854948418507677708448, 62401410239045405220, 996477584804288704656, 1097362800951343930080⟩,
   ⟨3, 5, 4, 3854948418507677708448, 996477584804288704656, 1097362800951343930080, 62401410239045405220⟩,
   ⟨3, 8, 7, 6127818485474258792604, -333563902005079075176, 1026434075403384298728, 1871069817661143267168⟩,
   ⟨6, 4, 4, 6127818485474258792604, 1871069817661143267168, -333563902005079075176, 1026434075403384298728⟩,
   ⟨6, 5, 5, 1168446146527995652548, 751896472984238012508, 253967749701293885796, -243770703894868284288⟩,
   ⟨7, 5, 5, 6127818485474258792604, 1026434075403384298728, 1871069817661143267168, -333563902005079075176⟩,
   ⟨6, 8, 7, 25372362627817687199424, 932270122617693933348, -1713364435420646697612, -1020465659389687977312⟩,
   ⟨7, 8, 7, 25372899647950971207168, -1713364435420646697612, -1020465659389687977312, 932270122617693933348⟩]
def cert9_204 : List Row :=
  [⟨2, 0, 0, 1786606507456831880820, -2299439366398424633760, 654095977802066155356, 1066155448531468131252⟩,
   ⟨3, 0, 0, 4115822955275056789764, -1577554387896598871760, 481959238579195244868, 1620640614659132202318⟩,
   ⟨7, 0, 0, 81105808194341510580, -35801335937606315076, 14415059354415744024, 18731981403469405071⟩,
   ⟨2, 1, 1, 429801705317901744828, 150244078821609528756, 237715220448367457796, -519178449207399829848⟩,
   ⟨6, 1, 1, 193742448793892166168, 22348405837525111344, -18945185066553980520, -18955634256450679788⟩,
   ⟨2, 5, 4, 65931173112819550536, 11224841300569636740, 32244373239763469148, -39126589676271305208⟩,
   ⟨3, 4, 3, 196561318714486345620, 3190218053846107284, 50807176413104671560, 55949540780093324364⟩,
   ⟨3, 5, 4, 196561318714486345620, 50807176413104671560, 55949540780093324364, 3190218053846107284⟩,
   ⟨3, 8, 7, 312438815749690189560, -17014496287179238848, 52330299505105894272, 95402711324540732112⟩,
   ⟨6, 4, 4, 312438815749690189560, 95402711324540732112, -17014496287179238848, 52330299505105894272⟩,
   ⟨6, 5, 5, 4108171894502375051352, 1667780477704757664938, 613766179472988228331, -513299175228218374645⟩,
   ⟨7, 5, 5, 2492943194006109588744, 405720672495016702824, 696767254204833135324, -97597041202847578392⟩,
   ⟨6, 8, 7, 1293692498946704764908, 47530149704732139588, -87351208617214842300, -52022497576474617192⟩,
   ⟨7, 8, 7, 1293692498946704764908, -87351208617214842300, -52022497576474617192, 47530149704732139588⟩]
def cert9_205 : List Row :=
  [⟨0, 1, 0, 781921051253924400, 322955610912916800, -765448147610044080, 252729021694269120⟩,
   ⟨0, 8, 7, 9335619339142981248, -1221199929918657312, -551733897703912560, 794600852085069120⟩,
   ⟨2, 1, 1, 35292010012943519472, 6062245289680114080, 9091489244476861469, -21598249933397327411⟩,
   ⟨6, 1, 1, 800453067853289760, 92334959898592320, -78318541885816960, -78246292308431520⟩,
   ⟨2, 5, 4, 12918874682713140960, 150640368848642400, 17131147411100859318, -26124666048453528283⟩,
   ⟨3, 4, 3, 812049125023652880, 13113298295457360, 209921147093395920, 231176658631595040⟩,
   ⟨3, 5, 4, 821369320506374640, 232029517773340560, 239893727207447040, 0⟩,
   ⟨3, 8, 7, 1290847074356963760, -70226589218647680, 216264234990323520, 394157569426267920⟩,
   ⟨6, 4, 4, 1290847074356963760, 394157569426267920, -70226589218647680, 216264234990323520⟩,
   ⟨6, 5, 5, 24171062735271549552, 10178847739129283116, -1404696395203863272, 5910521177170690080⟩,
   ⟨7, 5, 5, 10168441646015518320, 1214449521234571440, 3944176679048555040, -1778965219172996400⟩,
   ⟨6, 8, 7, 5345132109340929360, 196420797490516560, -360995013406350960, -215014742299069440⟩,
   ⟨7, 8, 7, 5345132109340929360, -360995013406350960, -215014742299069440, 196420797490516560⟩]
def cert9_206 : List Row :=
  [⟨1, 0, 0, 5824908626968073412, 2405622620388182580, -5702185960800702912, 1883056589672132952⟩,
   ⟨2, 0, 0, 69066843847002108954, -89175235043131714953, 25360568850563546598, 41362336079313032961⟩,
   ⟨3, 0, 0, 170092058253684439950, -65046449303359051374, 19880090137784682036, 66908043718475152725⟩,
   ⟨7, 0, 0, 2496669920508985452, -1102049542182987090, 443765160861211728, 576632900765084856⟩,
   ⟨1, 4, 3, 43821318744379988658, 17546865126341407065, -24815015146435457493, 16356967837451809722⟩,
   ⟨1, 8, 7, 2496669920508985452, 576632900765084856, -1102049542182987090, 443765160861211728⟩,
   ⟨2, 5, 4, 35798692611686644332, 4270748782624493400, 14236944936016499550, -14032109649577142970⟩,
   ⟨3, 4, 3, 6049736551386696168, 98178132933896400, 1563977657636969652, 1722001765515788988⟩,
   ⟨3, 5, 4, 6118952135105093130, 1728916920965915604, 1787119479337814622, 0⟩,
   ⟨3, 8, 7, 9616548120875152380, -523289448537667812, 1611103161445239924, 2936507956052841324⟩,
   ⟨6, 4, 4, 9616548120875152380, 2936507956052841324, -523289448537667812, 1611103161445239924⟩,
   ⟨6, 5, 5, 34595047900005824616, 14927985112598947620, -1941514430213044302, 8392757693854133754⟩,
   ⟨7, 5, 5, 15656466858968458908, 2741248975200192072, 4860308470892541282, -781497938153815344⟩,
   ⟨6, 8, 7, 39819390678601065686, 1463274944141915916, -2689099061059422396, -1601285348151850284⟩,
   ⟨7, 8, 7, 39819578045994371394, -2689099061059422396, -1601285348151850284, 1463274944141915916⟩]
def cert9_207 : List Row :=
  [⟨0, 8, 7, 95668400027768063496, 757533793291968203, -24842315539469880438, 10157878443525052023⟩,
   ⟨1, 4, 3, 169528644836125344, 97253109733576608, -123736424679240912, 24113988274104036⟩,
   ⟨1, 8, 7, 81379471054137214728, 12218819494407035587, -16824256546150646208, 6319569957289183980⟩,
   ⟨2, 5, 4, 204116385592921032, 29959803613280772, 206618571704008044, -313725423202484832⟩,
   ⟨3, 4, 3, 558762516169643016, 9012298647897468, 144440354005491852, 159076072843793028⟩,
   ⟨3, 5, 4, 47452663042029912744, 11461208123734255656, 12325781422664175312, 3101205037433258448⟩,
   ⟨3, 8, 7, 888320355915731508, -48471552187340436, 148595467849514532, 271099686354321132⟩,
   ⟨6, 4, 4, 888320355915731508, 271099686354321132, -48471552187340436, 148595467849514532⟩,
   ⟨6, 5, 5, 8122029686868677580, 7668491846804215812, 5040522421582776816, -7113307870455904428⟩,
   ⟨7, 5, 5, 888320355915731508, 148595467849514532, 271099686354321132, -48471552187340436⟩,
   ⟨6, 8, 7, 3677748575259564036, 135219276238338072, -248447151915011280, -147850412953344948⟩,
   ⟨7, 8, 7, 3677748575259564036, -248447151915011280, -147850412953344948, 135219276238338072⟩]
def cert9_208 : List Row :=
  [⟨7, 0, 0, 7207614870922065600, -3181014384373425600, 1280458954722467520, 1664328201106771200⟩,
   ⟨4, 1, 1, 6382471509678559680, 6460441137281728800, -9807559831236625920, 934171312879284480⟩,
   ⟨6, 1, 1, 17354648097024638400, 1997193841328125440, -2056604635320132480, -1160280417123938880⟩,
   ⟨6, 2, 2, 47118810970057801660, 11021115270182592960, 13271484473325014235, -28516713179464702180⟩,
   ⟨7, 2, 2, 128394460448162640606, -45607507584195237198, 16040117907415990080, 9767993043960128988⟩,
   ⟨4, 3, 3, 17466153956652139200, 283100988054265920, 4514748360917921280, 4971787716478080960⟩,
   ⟨7, 3, 3, 5865208216406542080, 3500664515305594560, 7382307384338483520, -1081687639734313920⟩,
   ⟨4, 5, 4, 120785851591261009370, 31768384624844550970, 7114073844234551040, 29459228636587780800⟩,
   ⟨4, 8, 7, 5293430947316635200, 1150665056764755840, -1104527487310188480, 3406504011620149440⟩,
   ⟨6, 5, 5, 5916005330236848000, 3610931420937234240, 1834863934087800000, -2235692485531391040⟩,
   ⟨7, 5, 5, 27763720093251838080, 4650450263288121600, 8477542716679713600, -1511523874950566400⟩,
   ⟨6, 8, 7, 114951995336166752946, 4223682668604548160, -7762666261067847360, -4623776312553699840⟩,
   ⟨7, 8, 7, 114958824413965741440, -7762666261067847360, -4623776312553699840, 4223682668604548160⟩]
def cert9_209 : List Row :=
  [⟨0, 1, 0, 46260689284915194474, 19105710540700117950, -45285529945395161268, 14953558310993305080⟩,
   ⟨0, 2, 1, 46260689284915194474, -45285529945395161268, 14953558310993305080, 19105710540700117950⟩,
   ⟨0, 3, 2, 14587246312099844922, -10639774543202283402, 2074095336200413680, 8364580154060150727⟩,
   ⟨0, 8, 7, 244943968575152080080, -33891466506884970126, -6001495214747648616, 36806828929911373410⟩,
   ⟨4, 1, 1, 28187624681975299464, 34043155199630963904, -54466770383142763030, 5698744201963555974⟩,
   ⟨6, 1, 1, 47361297939124768830, 5461226832818024730, -4633181705508520098, -4631588698337859258⟩,
   ⟨6, 2, 2, 140849769408658525908, 24047797297220441514, 35443335115307076262, -82115632744462090833⟩,
   ⟨7, 2, 2, 254871191010917769750, -62516004123629625642, 28058830052227370550, -188883621510450822⟩,
   ⟨4, 3, 3, 48048760183623454332, 777785751075155130, 12419482154264573850, 13677756961660771518⟩,
   ⟨7, 3, 3, 15246273378602234430, 8490409618188145032, 18166733424574752402, -2556329774291049834⟩,
   ⟨4, 5, 4, 48048760183623454332, 13677756961660771518, 777785751075155130, 12419482154264573850⟩,
   ⟨4, 8, 7, 14562156449161936692, 3165758908840820754, -3039218730545283594, 9370227478544126964⟩,
   ⟨6, 5, 5, 14562156449161936692, 9370227478544126964, 3165758908840820754, -3039218730545283594⟩,
   ⟨7, 5, 5, 76376888098051039884, 12793468699468452996, 23321863929550296726, -4158226617575990652⟩,
   ⟨6, 8, 7, 316249255355325736290, 11619473953158700002, -21354818675218291494, -12718887851990278728⟩,
   ⟨7, 8, 7, 316248296673114529878, -21354818675218291494, -12718887851990278728, 11619473953158700002⟩]
def cert9_210 : List Row :=
  [⟨1, 0, 0, 559821190464503485224, 231224042079421023159, -548044350549556880625, 180958213930894710240⟩,
   ⟨7, 0, 0, 239947248333540872712, -105900257298126373152, 42627570025291594560, 55407134421354299318⟩,
   ⟨1, 2, 1, 559821190464503485224, 180958213930894710240, 231203977391820847512, -548015025236910470064⟩,
   ⟨1, 8, 7, 239947248333540872712, 55407134421354299318, -105900257298126373152, 42627570025291594560⟩,
   ⟨6, 2, 2, 679826158432763106576, 155068233900827903544, 185755556881044969350, -386949677317818503952⟩,
   ⟨7, 2, 2, 4688868382209516174768, -1059034545511269095346, 631159682653888536120, -36818641829088318268⟩,
   ⟨4, 3, 3, 581448413492041132464, 9424036314414955464, 150283080206812327488, 165511625150630266704⟩,
   ⟨7, 3, 3, 176235747839857504176, -36776727080643728640, 113401873787871315528, 38310302063650809024⟩,
   ⟨4, 5, 4, 4239220476448253266152, 1234128001716659110735, 30528862650466186104, 923252943849019082911⟩,
   ⟨4, 8, 7, 176235747839857504176, 38310302063650809024, -36776727080643728640, 113401873787871315528⟩,
   ⟨6, 5, 5, 176235747839857504176, 113401873787871315528, 38310302063650809024, -36776727080643728640⟩,
   ⟨7, 5, 5, 924262907848304263008, 154816254320228573184, 282219588608621703984, -50317249323971646912⟩,
   ⟨6, 8, 7, 3827036370094169098272, 140608293480483892056, -258419195344500563688, -153918961179557787024⟩,
   ⟨7, 8, 7, 3827036370094169098272, -258419195344500563688, -153918961179557787024, 140608293480483892056⟩]
def cert9_211 : List Row :=
  [⟨0, 2, 1, 142525116094561200, -139523534447340706, 46072129216377264, 58863962164438990⟩,
   ⟨0, 3, 2, 44943652718764800, -32779555406838240, 6389814973493952, 25770654940360512⟩,
   ⟨0, 8, 7, 780396983751861567, -108103542898439868, -18856793423307840, 117483685242779856⟩,
   ⟨1, 2, 1, 142525116094561200, 46072129216377264, 58865342708366948, -139525552165389260⟩,
   ⟨1, 8, 7, 61089171440016720, 14107177515066636, -26961306451615536, 10854869167510368⟩,
   ⟨6, 2, 2, 198528815525856816, 20043892076640432, 38509871128480752, -81685088816355024⟩,
   ⟨7, 2, 2, 899410424136063840, -58915266498728640, 78822373545355440, -113272195135013200⟩,
   ⟨4, 3, 3, 148035598732253232, 2398623204881904, 38265612146313552, 42139134805255488⟩,
   ⟨7, 3, 3, 45954884904937008, 9008271262326336, 42886992088916976, 635710550979504⟩,
   ⟨4, 5, 4, 148035598732253232, 42139134805255488, 2398623204881904, 38265612146313552⟩,
   ⟨4, 8, 7, 44865489844471296, 9754429353068400, -9364889376290448, 28871411692163040⟩,
   ⟨6, 5, 5, 44865489844471296, 28871411692163040, 9754429353068400, -9364889376290448⟩,
   ⟨7, 5, 5, 235312024850651187, 39416502997583712, 71851222194303552, -12808941024847968⟩,
   ⟨6, 8, 7, 974364769421639962, 35798596426424832, -65793599436556992, -39188911098905568⟩,
   ⟨7, 8, 7, 974348448272689244, -65793599436556992, -39188911098905568, 35798596426424832⟩]
def cert9_212 : List Row :=
  [⟨2, 0, 0, 5055150233638202544, -4948694131470244848, 1634057893439870976, 2087851513378764672⟩,
   ⟨7, 0, 0, 2166771152662456032, -956373925980432960, 384929686497554352, 500347286425924476⟩,
   ⟨2, 1, 1, 5055150233638202544, 1634057893439870976, 2087851513378764672, -4948694131470244848⟩,
   ⟨4, 1, 1, 1594028668031187696, 913954749275850408, -1162578530383001424, 226760152585405824⟩,
   ⟨6, 1, 1, 5175454284055650672, 596976394067876592, -506264090207375280, -506099233680595632⟩,
   ⟨2, 5, 4, 36630784654523992392, 3877425509857320960, 15581686754459508510, -15888549117028982745⟩,
   ⟨4, 3, 3, 57646386512677785042, -1486923443289035136, 15296347752013546764, 17655279963313016094⟩,
   ⟨7, 3, 3, 1591432177734408240, -332134383796372080, 1024099047888097104, 345972924472323456⟩,
   ⟨4, 5, 4, 20814764464132509024, 6118732867669717680, 5625728976355488, 4904986544807790672⟩,
   ⟨4, 8, 7, 1591432177734408240, 345972924472323456, -332134383796372080, 1024099047888097104⟩,
   ⟨6, 5, 5, 1591432177734408240, 1024099047888097104, 345972924472323456, -332134383796372080⟩,
   ⟨7, 5, 5, 8345985310614764736, 1397980922730727104, 2548455226289036064, -454385801936404800⟩,
   ⟨6, 8, 7, 34558072675092014606, 1269776486921467536, -2333595654230536080, -1389771431351203824⟩,
   ⟨7, 8, 7, 34558324313487188546, -2333595654230536080, -1389771431351203824, 1269776486921467536⟩]
def cert9_213 : List Row :=
  [⟨0, 1, 0, 1654514223969120433920, 683331047096567950080, -1619671826580924340224, 534827468895675411456⟩,
   ⟨0, 3, 2, 547018976968409417472, -519638049001777305600, 78412049189114344704, 379247958152293636224⟩,
   ⟨0, 8, 7, 6151648436766040336128, -838622211560560627200, -177476379812914710528, 902171597382316445184⟩,
   ⟨2, 1, 1, 1654514223969120433920, 534827468895675411456, 683331047096567950080, -1619671826580924340224⟩,
   ⟨4, 1, 1, 627962596139840113152, 635636039124516708096, -964927884838684935168, 91869342253006526208⟩,
   ⟨6, 1, 1, 1693886799220408945152, 195330610214514238464, -165681420922874368512, -165684593316335917824⟩,
   ⟨2, 5, 4, 5439810929896297963008, -649081219413373883136, 5072606695470795629850, -6600470241297418581381⟩,
   ⟨4, 3, 3, 15691882009802110202610, 950937629673252469248, 3817141191494209522944, 4113686144393110098450⟩,
   ⟨7, 3, 3, 520837213730242945536, -108724268714218020864, 335166541606146362112, 113242860444668258304⟩,
   ⟨4, 5, 4, 1718469676153954563840, 489169416686004198144, 27847269805479860736, 444223911633827060736⟩,
   ⟨4, 8, 7, 520837213730242945536, 113242860444668258304, -108724268714218020864, 335166541606146362112⟩,
   ⟨6, 5, 5, 5045620565843941803096, 2229433332144529956864, -151999595325063630744, 1000036763277651171072⟩,
   ⟨7, 5, 5, 2731630631182035238656, 457563639528261826560, 834085688910545111040, -148696426329739352064⟩,
   ⟨6, 8, 7, 11310817022088458523142, 415605750217190717184, -763801311769920103680, -454883153664632749056⟩,
   ⟨7, 8, 7, 11310909519010010760474, -763801311769920103680, -454883153664632749056, 415605750217190717184⟩]
def cert9_214 : List Row :=
  [⟨1, 0, 0, 20800409019977961738, 8590881565529921112, -20362739623757655306, 6724038028650254676⟩,
   ⟨2, 0, 0, 20800409019977961738, -20362739623757655306, 6724038028650254676, 8590881565529921112⟩,
   ⟨7, 0, 0, 8914949478870265194, -3934750450785293958, 1583987092180132458, 2058698820111792950⟩,
   ⟨1, 8, 7, 8914949478870265194, 2058698820111792950, -3934750450785293958, 1583987092180132458⟩,
   ⟨2, 5, 4, 107229963466465115472, 27242423805470791711, 42967485164334602512, -52256187227233500966⟩,
   ⟨4, 3, 3, 235762400506480210314, 4079215544459574792, 68499877197308883995, 66647232165849464813⟩,
   ⟨7, 3, 3, 6547944482514740760, -1366862040148964814, 4213422761659942194, 1423652022946572510⟩,
   ⟨4, 5, 4, 114016297007547796680, 30113758260906931491, 6466736293762926090, 27896803526820039387⟩,
   ⟨4, 8, 7, 6547944482514740760, 1423652022946572510, -1366862040148964814, 4213422761659942194⟩,
   ⟨6, 5, 5, 6547944482514740760, 4213422761659942194, 1423652022946572510, -1366862040148964814⟩,
   ⟨7, 5, 5, 34341660788583184764, 5752405934996189742, 10486114225458005862, -1869497987370722982⟩,
   ⟨6, 8, 7, 142198511111867208768, 5224800534956978430, -9602227202622465138, -5718766134206738340⟩,
   ⟨7, 8, 7, 142198102973545965528, -9602227202622465138, -5718766134206738340, 5224800534956978430⟩]
def cert9_215 : List Row :=
  [⟨0, 3, 2, 11206229450807559168, -12799271872736084736, 1617586729236301824, 8940077995135472640⟩,
   ⟨0, 8, 7, 153517629550909688064, -21153463945585171200, -3949295923475046144, 22911526483539902208⟩,
   ⟨1, 8, 7, 13914284690432206080, 3213161500331502720, -6141920709636391680, 2471962378854608640⟩,
   ⟨2, 5, 4, 58251822677122314240, -5605452278480710656, 52473008958702640074, -68191955456500068765⟩,
   ⟨4, 3, 3, 298277352250640279010, 18024871776215496192, 72577516709094388992, 78220238596991374338⟩,
   ⟨7, 3, 3, 10219782052342646784, -2133017182699603200, 6575536805407105536, 2221742566880508672⟩,
   ⟨4, 5, 4, 33718034358192248064, 9598297832106407424, 545818643463405312, 8715566647337501952⟩,
   ⟨4, 8, 7, 10219782052342646784, 2221742566880508672, -2133017182699603200, 6575536805407105536⟩,
   ⟨6, 5, 5, 81994315274276597400, 35552523323555842560, 11742552144642973224, -8998410569646161664⟩,
   ⟨7, 5, 5, 53597754500952549888, 8978678871614419968, 16366377868132900608, -2917266240009977856⟩,
   ⟨6, 8, 7, 221929470111699018838, 8154053004643273728, -14986052776205102592, -8925946424261298432⟩,
   ⟨7, 8, 7, 221929347389688508362, -14986052776205102592, -8925946424261298432, 8154053004643273728⟩]
def cert9_216 : List Row :=
  [⟨3, 0, 0, 276432500370660480, -201621542914693440, 39318569456886720, 158503293689751360⟩,
   ⟨7, 0, 0, 375767458979996160, -165837636328351680, 66757756482869760, 86769292837587360⟩,
   ⟨4, 1, 1, 280295121651874560, 170704009108886400, -222793080314555520, 39938046454817280⟩,
   ⟨6, 1, 1, 897549290354566080, 103525538301218880, -87790475507845440, -87783534589101120⟩,
   ⟨6, 2, 2, 4073473729622912020, 344101252438722240, 765996647671508025, -1698989890120786540⟩,
   ⟨7, 2, 2, 7695656877553907178, -2930139948799361274, 986498899292712960, 722467917592333044⟩,
   ⟨3, 5, 4, 910594747134515520, 235364819390205120, 259204385599568640, 14758128480110400⟩,
   ⟨3, 8, 7, 1447426225576457280, -78782898207404160, 242470584954702720, 441978618111750720⟩,
   ⟨4, 5, 4, 6496386539033492990, 1707948458259915550, 384002859070131840, 1583856924414811200⟩,
   ⟨4, 8, 7, 275995222489768320, 60006883111560000, -57611360807542080, 177607699289032320⟩,
   ⟨6, 5, 5, 275995222489768320, 177607699289032320, 60006883111560000, -57611360807542080⟩,
   ⟨7, 5, 5, 1447426225576457280, 242470584954702720, 441978618111750720, -78782898207404160⟩,
   ⟨6, 8, 7, 5993200660208440518, 220200647163552000, -404700678765694080, -241049431841803200⟩,
   ⟨7, 8, 7, 5993330635507944960, -404700678765694080, -241049431841803200, 220200647163552000⟩]
def cert9_217 : List Row :=
  [⟨0, 1, 0, 35954182340641619670, 14848385515012248139, -35196369670193588947, 11623274882220193500⟩,
   ⟨0, 2, 1, 35954182340641619670, -35197586559488404590, 11623274882220193500, 14849218123477122000⟩,
   ⟨0, 8, 7, 196147456263971009490, -27168072881313671450, -4746050253150034290, 29523118200839291490⟩,
   ⟨4, 1, 1, 17592295796890787280, 19852369731640276740, -31172034960528168630, 3159220551838233960⟩,
   ⟨6, 1, 1, 36810406192213864980, 4245022130897809800, -3600086795818097200, -3601049385870454980⟩,
   ⟨6, 2, 2, 174420214242414148470, 11022618689548938780, 30020420943406174428, -65355871815357625383⟩,
   ⟨7, 2, 2, 239361492779495005920, -67862396215054540716, 27472801389317220090, 6190075373303316514⟩,
   ⟨3, 5, 4, 37344643671272432880, 9652371750017638950, 10630446946695957150, 604987847906864730⟩,
   ⟨3, 8, 7, 59361003348799577040, -3231414805765067460, 9943951601465661780, 18126533275949355180⟩,
   ⟨4, 5, 4, 37344643671272432880, 10630446946695957150, 604987847906864730, 9652371750017638950⟩,
   ⟨4, 8, 7, 11318615130648956130, 2460568506662816550, -2362195988485992120, 7282956336138963480⟩,
   ⟨6, 5, 5, 11318615130648956130, 7282956336138963480, 2460568506662816550, -2362195988485992120⟩,
   ⟨7, 5, 5, 59361003348799577040, 9943951601465661780, 18126533275949355180, -3231414805765067460⟩,
   ⟨6, 8, 7, 245795328585340759610, 9030676089059135610, -16597458977779021650, -9886281132740579490⟩,
   ⟨7, 8, 7, 245796856863277234130, -16597458977779021650, -9886281132740579490, 9030676089059135610⟩]
def cert9_218 : List Row :=
  [⟨1, 0, 0, 11537260410501339360, 4765191648621493320, -11294545148401404120, 3729432099575711760⟩,
   ⟨3, 0, 0, 3638292031277141700, -2653296961590456720, 517110227084400180, 2086097358127090350⟩,
   ⟨7, 0, 0, 4944957930252897480, -2182487838721907640, 878746220012416140, 1141972058979899455⟩,
   ⟨1, 2, 1, 11537260410501339360, 3729432099575711760, 4765191648621493320, -11294545148401404120⟩,
   ⟨1, 8, 7, 4944957930252897480, 1141972058979899455, -2182487838721907640, 878746220012416140⟩,
   ⟨6, 2, 2, 35005133019994271520, 2866769421027749160, 5397127774147154090, -7713276582316415880⟩,
   ⟨7, 2, 2, 110156252109595544838, -25712488356947184274, 17444874272855033825, 313057139197789029⟩,
   ⟨3, 5, 4, 11983700531151019440, 3097300182018249900, 3411342454090979100, 193977257662197240⟩,
   ⟨3, 8, 7, 19048761654445519920, -1037144734435064640, 3190561786980580320, 5816393449599652920⟩,
   ⟨4, 5, 4, 90522253572489850410, 26637833263331640210, 28755422618265420, 20640544879382043000⟩,
   ⟨4, 8, 7, 3631956090700235760, 789492100581219420, -757875969006825900, 2336987312789537100⟩,
   ⟨6, 5, 5, 3631956090700235760, 2336987312789537100, 789492100581219420, -757875969006825900⟩,
   ⟨7, 5, 5, 19048761654445519920, 3190561786980580320, 5816393449599652920, -1037144734435064640⟩,
   ⟨6, 8, 7, 78873169849899777018, 2897961743867901480, -5326089124956008640, -3172356708852366420⟩,
   ⟨7, 8, 7, 78873687341680160160, -5326089124956008640, -3172356708852366420, 2897961743867901480⟩]
def cert9_219 : List Row :=
  [⟨0, 2, 1, 1204908421032109080, -1179518732246795585, 389526197492343240, 497606354119374455⟩,
   ⟨0, 8, 7, 6902204034794733000, -957528414979337160, -163762262900064360, 1041609548802390120⟩,
   ⟨1, 2, 1, 1204908421032109080, 389526197492343240, 497672866485630700, -1179615942628247020⟩,
   ⟨1, 8, 7, 516448902099948300, 119257450602308235, -227941870742902260, 91751352728389200⟩,
   ⟨6, 2, 2, 3877128923954104980, 170203393217865420, 522572175813111480, -771360109856952840⟩,
   ⟨7, 2, 2, 8918664027528561264, -973754988849554532, 1186558150486431240, -767109310180396448⟩,
   ⟨3, 5, 4, 1251479183401821780, 323493026968123740, 356254747361543520, 20250172294093980⟩,
   ⟨3, 8, 7, 1989336147792802200, -108294399659719980, 333240586010212860, 607458829755784860⟩,
   ⟨4, 5, 4, 1251479183401821780, 356254747361543520, 20250172294093980, 323493026968123740⟩,
   ⟨4, 8, 7, 379331602744744440, 82451303448761520, -79147126494994320, 244067866070922180⟩,
   ⟨6, 5, 5, 379331602744744440, 244067866070922180, 82451303448761520, -79147126494994320⟩,
   ⟨7, 5, 5, 1989336147792802200, 333240586010212860, 607458829755784860, -108294399659719980⟩,
   ⟨6, 8, 7, 8237134237371461604, 302673546136176840, -556254160682618160, -331277990229926460⟩,
   ⟨7, 8, 7, 8237186216992795860, -556254160682618160, -331277990229926460, 302673546136176840⟩]
def cert9_220 : List Row :=
  [⟨2, 0, 0, 27571879073749823736, -26991168232314767712, 8912722826586576228, 11387401790910696936⟩,
   ⟨3, 0, 0, 395710010275317884916, -152368676480043135420, 46514598801964692168, 156129880850972250558⟩,
   ⟨7, 0, 0, 11817975018678333120, -5216209663416643584, 2100407341681766964, 2729369254493371259⟩,
   ⟨2, 1, 1, 27571879073749823736, 8912722826586576228, 11387401790910696936, -26991168232314767712⟩,
   ⟨4, 1, 1, 85189601244556128012, 124972056128938832850, -209310281669345831348, 23535768927284536692⟩,
   ⟨6, 1, 1, 28227301251509857728, 3255037084885971924, -2761004330615825404, -2760923474191231272⟩,
   ⟨2, 5, 4, 82070402952988297848, -9554561125014796044, 76201953117712233150, -99137872068717439309⟩,
   ⟨3, 5, 4, 28636515616380759780, 7401516250922249148, 8151804107711528880, 463549882198158756⟩,
   ⟨3, 8, 7, 45519579640909303776, -2477359993139610348, 7625650259897183052, 13899704526278855592⟩,
   ⟨4, 5, 4, 268868882398938818964, 125600230657477852428, -102469993739540236656, 222916796545063966776⟩,
   ⟨4, 8, 7, 8680098893029258464, 1887051845654903004, -1811749905880715724, 5584672390292103108⟩,
   ⟨6, 5, 5, 265637658976740894888, 113328607280409193596, -15338201544069492528, 65005654542396739248⟩,
   ⟨7, 5, 5, 45519579640909303776, 7625650259897183052, 13899704526278855592, -2477359993139610348⟩,
   ⟨6, 8, 7, 188484815653504075860, 6925837905034970592, -12728094933909882912, -7579804667152310208⟩,
   ⟨7, 8, 7, 188484815653504075860, -12728094933909882912, -7579804667152310208, 6925837905034970592⟩]
def cert9_221 : List Row :=
  [⟨0, 1, 0, 18225402992490004080, 7526945764603151964, -17841572872161059868, 5891922901511990574⟩,
   ⟨0, 8, 7, 368361498795825589824, 30648764113877788380, -134934484526221776324, 45597451641526209348⟩,
   ⟨2, 1, 1, 18225402992490004080, 5891922901511990574, 7526945764603151964, -17841572872161059868⟩,
   ⟨4, 1, 1, 372779071863781595166, 147344117097795135075, -167881506412416706931, 79612857514551935919⟩,
   ⟨6, 1, 1, 18660149353270747014, 2151537545245238304, -1825275726086459680, -1825151388502938804⟩,
   ⟨2, 5, 4, 5747007447918409596, 817270936482717948, 3295550696095792806, -4192103797198094778⟩,
   ⟨3, 5, 4, 18930397091053371000, 4893181261880554104, 5388607066410430632, 306802987337761530⟩,
   ⟨3, 8, 7, 30091498107013044702, -1638458506846343490, 5040247024271496114, 9188423084609215524⟩,
   ⟨4, 5, 4, 18930397091053371000, 5388607066410430632, 306802987337761530, 4893181261880554104⟩,
   ⟨4, 8, 7, 5737868635529625210, 1247192458424661672, -1197184422930754566, 3692080205068891944⟩,
   ⟨6, 5, 5, 150570404582282816670, 101673204459107201844, -16490306478495842454, 56399527885069353600⟩,
   ⟨7, 5, 5, 30091498107013044702, 5040247024271496114, 9188423084609215524, -1638458506846343490⟩,
   ⟨6, 8, 7, 124598568108686318724, 4578545006780977386, -8414235120816481110, -5010680278307781924⟩,
   ⟨7, 8, 7, 124598568108686318724, -8414235120816481110, -5010680278307781924, 4578545006780977386⟩]
def cert9_222 : List Row :=
  [⟨1, 0, 0, 8000243531056309030344, 4762268191846322428124, -10122751434173797077764, 2759369122343577237186⟩,
   ⟨2, 0, 0, 1132372136912522233728, -1108518396933279451350, 366043877759551405260, 467675815268710198458⟩,
   ⟨3, 0, 0, 13995694878001343597706, -5400758936141169902070, 1648128677004258068928, 5527388736712122375543⟩,
   ⟨7, 0, 0, 485384210508555836016, -214253862696441928206, 86245954759784714664, 112093475808363605479⟩,
   ⟨1, 8, 7, 485384210508555836016, 112093475808363605479, -214253862696441928206, 86245954759784714664⟩,
   ⟨2, 5, 4, 799422637142190544560, -14254937705313254334, 634054940436514536996, -819838000187488421370⟩,
   ⟨3, 5, 4, 1189678419144937326528, 336101345293114519272, 347462938640062902888, 0⟩,
   ⟨3, 8, 7, 1869617457832542402600, -101790283815327308586, 313183046097371453850, 570913836740435362020⟩,
   ⟨4, 5, 4, 14259512958837576720510, 5591299985495737973687, -3130570565504046000798, 8783537831509615658345⟩,
   ⟨4, 8, 7, 356516708338412396082, 77512975663062327696, -74426534049349101774, 229368394635241408932⟩,
   ⟨6, 5, 5, 11706979415087707369608, 4988296969773362271642, -679698584443041129347, 2870510830524952145221⟩,
   ⟨7, 5, 5, 1869617457832542402600, 313183046097371453850, 570913836740435362020, -101790283815327308586⟩,
   ⟨6, 8, 7, 7741434033924164367486, 284464291695834776724, -522776559665206684068, -311316378227594991636⟩,
   ⟨7, 8, 7, 7741434033924164367486, -522776559665206684068, -311316378227594991636, 284464291695834776724⟩]
def cert9_223 : List Row :=
  [⟨0, 8, 7, 1400699550951709542534, 231853814512900955960, -664185474946464479814, 234626331865451105580⟩,
   ⟨1, 8, 7, 397380121520327795850, 35223779980523149015, -57325490737040766240, -17869148645626308030⟩,
   ⟨2, 5, 4, 5356559781358705920, 762923478474767610, 3071593720779118080, -3907970898178767420⟩,
   ⟨3, 5, 4, 193315992324531061986, 161205409093077689340, 90576766953511646574, -74271591896010677220⟩,
   ⟨3, 8, 7, 28047899864770675890, -1525846956949535220, 4697972574077682900, 8562769842796969800⟩,
   ⟨4, 5, 4, 17846615040776842320, 5212400694433552620, 0, 5041089313466185980⟩,
   ⟨4, 8, 7, 881241498830128792356, 278375900270126388966, -371730441028821684810, 344454237004048125666⟩,
   ⟨6, 5, 5, 34882020306972919080, 18126675558191630430, -2472958162019935590, 9847185319216515270⟩,
   ⟨7, 5, 5, 28047899864770675890, 4697972574077682900, 8562769842796969800, -1525846956949535220⟩,
   ⟨6, 8, 7, 116131761221332136280, 4266669097823323620, -7841694487614067080, -4670894376653535030⟩,
   ⟨7, 8, 7, 116131761221332136280, -7841694487614067080, -4670894376653535030, 4266669097823323620⟩]
def cert9_224 : List Row :=
  [⟨7, 0, 0, 18211310777018903544, -8038126987273370988, 3234249181711007460, 4204900888343390235⟩,
   ⟨6, 1, 1, 1513280790791254232748, 245707945876028271636, 28564743893782924308, -387460218253879784520⟩,
   ⟨5, 2, 2, 13398386120598607128, 1904362105594872924, 7682010039865649124, -9770598926567519040⟩,
   ⟨6, 2, 2, 18211310777018903544, 3234249181711007460, 4204900888343390235, -8038126987273370988⟩,
   ⟨7, 2, 2, 510218226885824973516, -30153153909490315704, 43415837267219929512, -66745217451158848888⟩,
   ⟨5, 3, 3, 1618371664616146427988, 344062264912982972980, 472474444893269504920, 9802262904570284148⟩,
   ⟨7, 3, 3, 136503409169920380588, -55231024487680281240, 163997259430541721718, 51413097668297716528⟩,
   ⟨5, 4, 4, 44135061910425594108, 12563519122948061268, 714701217776698152, 11408078931853371768⟩,
   ⟨6, 4, 4, 70153804977840579996, 21422942831585078784, -3817771062047678736, 11753455767547397904⟩,
   ⟨6, 8, 7, 290476287346509167904, 10671406790564550888, -19613572659998501184, -11684007883020324852⟩,
   ⟨7, 8, 7, 290476287346509167904, -19613572659998501184, -11684007883020324852, 10671406790564550888⟩]
def cert9_225 : List Row :=
  [⟨0, 1, 0, 19602519263137770960, 8095851783944132208, -19189582907777650368, 6336739553586097656⟩,
   ⟨0, 2, 1, 19602519263137770960, -19189828841223055756, 6336739553586097656, 8096020054196251684⟩,
   ⟨0, 3, 2, 10685326075766518176, -19824930929441774136, 2044752416020674360, 12498535554725840256⟩,
   ⟨0, 8, 7, 175419011607300565650, -22732829803001114472, -10628726691151520952, 15096889378011513072⟩,
   ⟨6, 1, 1, 20229915637476528165, 2327749339095660480, -2397221224668860148, -1352805009741553368⟩,
   ⟨5, 2, 2, 6828596177634735504, 1163077495116633096, 3339218751479164008, -4052037633775082952⟩,
   ⟨6, 2, 2, 10229342301121751808, 2979040849383727128, 2967016801713170206, -5239827536258827512⟩,
   ⟨7, 2, 2, 175878925760213239746, -10437404827664206392, 15134356576277778840, -22939059646293579776⟩,
   ⟨5, 3, 3, 20359834972775057760, 5262945594763544688, 5795458114803236880, 330030214515617616⟩,
   ⟨7, 3, 3, 17591248173227376648, 17889391410495108504, 34521736089505958920, -6344668173225961568⟩,
   ⟨5, 4, 4, 20359834972775057760, 5795458114803236880, 330030214515617616, 5262945594763544688⟩,
   ⟨6, 4, 4, 32363687557741652112, 9882571423550994168, -1761755492945688240, 5421442628730976848⟩,
   ⟨6, 8, 7, 134004260106710182371, 4924032579443158896, -9049524142949978688, -5389696329323890584⟩,
   ⟨7, 8, 7, 134008210581964694976, -9049524142949978688, -5389696329323890584, 4924032579443158896⟩]
def cert9_226 : List Row :=
  [⟨1, 0, 0, 252268216995076737840, 149952345797886150951, -323545180908920737905, 92060380388421332238⟩,
   ⟨7, 0, 0, 14005880818906228560, -6182583753800278440, 2488842457905087900, 3234605051336018745⟩,
   ⟨1, 2, 1, 32679676462295390220, 10564228286987690700, 13496980843099658520, -31991773225003168500⟩,
   ⟨1, 4, 3, 664943291757592234002, 261898036910968380615, -255024102635160483240, 77906109796072824420⟩,
   ⟨1, 8, 7, 14005880818906228560, 3234605051336018745, -6182583753800278440, 2488842457905087900⟩,
   ⟨5, 2, 2, 116181167224144911042, 40968696837120919020, 61429031506937424411, -91523535977405511166⟩,
   ⟨6, 2, 2, 14005880818906228560, 2488842457905087900, 3234605051336018745, -6182583753800278440⟩,
   ⟨7, 2, 2, 448828068325319711952, -42705545694010907400, 38035494524070545040, -47964626712608258048⟩,
   ⟨5, 3, 3, 33942256627636082880, 8773970793661970820, 9662318965612120500, 549040782559319820⟩,
   ⟨7, 3, 3, 10769317450900899660, 5996721699003932820, 12833027162777564820, -1805304796112830320⟩,
   ⟨5, 4, 4, 33942256627636082880, 9662318965612120500, 549040782559319820, 8773970793661970820⟩,
   ⟨6, 4, 4, 53953404527375961300, 16475496167694453120, -2937475003965232500, 9037872291344408820⟩,
   ⟨6, 8, 7, 223404053519750005980, 8209060016276033640, -15086871620365434120, -8985468993947467560⟩,
   ⟨7, 8, 7, 223404053519750005980, -15086871620365434120, -8985468993947467560, 8209060016276033640⟩]
def cert9_227 : List Row :=
  [⟨0, 2, 1, 8005422924736699014, -5307371241942888021, 1495375879239432960, 2265573298402507881⟩,
   ⟨0, 3, 2, 1083904756624037040, -1665547712250284016, 158640931344637896, 1097134949062113192⟩,
   ⟨0, 8, 7, 29015649438882974868, -3929746038789058752, -1166441736971668080, 3441549324671662512⟩,
   ⟨1, 2, 1, 2855900897940309912, 923200400770708368, 1179492981378173842, -2795744027182624102⟩,
   ⟨1, 4, 3, 900502731175109832, 516336121643966988, -656775883325046408, 128053697451104040⟩,
   ⟨1, 8, 7, 1224096245302733880, 282679042864613318, -540253087540155528, 217509218798462976⟩,
   ⟨5, 2, 2, 2886852265570671552, 894312457649037504, 1235936108927467584, -1659236060811935760⟩,
   ⟨6, 2, 2, 1224096245302733880, 217509218798462976, 282679042864613318, -540253087540155528⟩,
   ⟨7, 2, 2, 21740427892237932486, -1294009922773668408, 1885363111381989624, -2829464623486210672⟩,
   ⟨5, 3, 3, 2966233420199128464, 766744271847037176, 844352253496158792, 48065653261267488⟩,
   ⟨7, 3, 3, 2745446997769215432, -1537129881062352192, 2530850848865374728, 1208253789100458408⟩,
   ⟨5, 4, 4, 2966233420199128464, 844352253496158792, 48065653261267488, 766744271847037176⟩,
   ⟨6, 4, 4, 4715046380270699088, 1439784795417057936, -256714284463587720, 789806075179463496⟩,
   ⟨6, 8, 7, 19522506834182491146, 717378140954241888, -1318406883141129936, -785193714512978232⟩,
   ⟨7, 8, 7, 19523515811670742872, -1318406883141129936, -785193714512978232, 717378140954241888⟩]
def cert9_228 : List Row :=
  [⟨2, 0, 0, 19580523065904528, -19168112781549396, 6329601320754852, 8086827749746284⟩,
   ⟨7, 0, 0, 8391652742530512, -3705715598553360, 1488263200064172, 1937033328329841⟩,
   ⟨2, 1, 1, 484445578690019772, 171084521440308672, 191433415381971281, -474976517556244475⟩,
   ⟨6, 1, 1, 2175731124746782680, 347548307459162544, -212753903376899984, -178382213626887024⟩,
   ⟨5, 3, 3, 2681161046486767404, 567525256385412044, 783144687337951208, 15689521687423500⟩,
   ⟨7, 3, 3, 6455117494254240, 3592153346339628, 7686371386676808, -1081310140643796⟩,
   ⟨5, 4, 4, 301196977674031404, 141774805787150340, -117154405560071628, 253411177334621544⟩,
   ⟨6, 4, 4, 32323403156413824, 9867962021309028, -1757226428991432, 5415126342402168⟩,
   ⟨6, 8, 7, 133848056635490232, 4916477054486232, -9037164491955936, -5385241539188028⟩,
   ⟨7, 8, 7, 133848056635490232, -9037164491955936, -5385241539188028, 4916477054486232⟩]
def cert9_229 : List Row :=
  [⟨0, 1, 0, 11307186906242458, 4669230373640448, -11068419443954026, 3655574063832614⟩,
   ⟨0, 3, 2, 4941159983468940, -8275061216162972, 819105044239482, 5338804279881114⟩,
   ⟨0, 8, 7, 461703716250645176, -23242727857846630, -70591415063682946, 74087553819248046⟩,
   ⟨2, 1, 1, 11307186906242458, 3655574063832614, 4669230373640448, -11068419443954026⟩,
   ⟨6, 1, 1, 11668654314429112, 1343066975372430, -1382545722443930, -780415872109412⟩,
   ⟨5, 3, 3, 24307488563829558, 10776592545601498, 8526934211982256, -3061971622865540⟩,
   ⟨7, 3, 3, 3559403835966440, -742832104897344, 2290398990100144, 773783442601400⟩,
   ⟨5, 4, 4, 403269577072536448, 117726087929250427, 2450682703210434, 85778824696470107⟩,
   ⟨6, 4, 4, 18668078255217776, 5700573162136314, -1015867119643838, 3127580655939894⟩,
   ⟨6, 8, 7, 77297649701125854, 2840258979311996, -5219722022805444, -3108398629421624⟩,
   ⟨7, 8, 7, 77288171736145502, -5219722022805444, -3108398629421624, 2840258979311996⟩]
def cert9_230 : List Row :=
  [⟨1, 0, 0, 3448453128673100499, 883319087552335537, -2100331153095458734, 589399099839457320⟩,
   ⟨2, 0, 0, 10536578388774480, -10314669171538200, 3402607997622960, 4353832887881400⟩,
   ⟨7, 0, 0, 4512154083804360, -1997182955126520, 805448269968720, 1044480111991750⟩,
   ⟨1, 4, 3, 3718247523055722384, 1550192723833507000, -2042998953354113492, 1125373141398852478⟩,
   ⟨1, 8, 7, 657862202786798520, 284902668921741780, -487115388413327520, 357347809489489560⟩,
   ⟨5, 3, 3, 203238102665706633, 49239189646761240, 53003362614587217, 12862515739806600⟩,
   ⟨7, 3, 3, 3476577736701720, 1931432075945400, 4134086528512920, -581037660589680⟩,
   ⟨5, 4, 4, 11070804282121080, 3233228015384640, 0, 3131385621000840⟩,
   ⟨6, 4, 4, 17399326403303880, 5309383493875440, -945168888228600, 2913827564886840⟩,
   ⟨6, 8, 7, 72030088142916960, 2648821132725120, -4865565059402880, -2893038683969280⟩,
   ⟨7, 8, 7, 72030088142916960, -4865565059402880, -2893038683969280, 2648821132725120⟩]
def cert9_231 : List Row :=
  [⟨0, 3, 2, 15288984855321408, -11148218123671860, 2170383993512196, 8766384991480536⟩,
   ⟨0, 8, 7, 3329100198062995818, -163034215506336223, -515252626807718646, 535829098262172309⟩,
   ⟨1, 4, 3, 18400115494485648, 18626379540970320, -28274251546880724, 2688905766706236⟩,
   ⟨1, 8, 7, 20777908197275460, 4796943689870101, -9170427931631736, 3688912043580456⟩,
   ⟨5, 3, 3, 50345878044725976, 13014896507170404, 14331670028445756, 814819929304920⟩,
   ⟨7, 3, 3, 15259355039710320, -3185205178191960, 9822283875075672, 3317895222015528⟩,
   ⟨5, 4, 4, 2382538169073961908, 669687114140283456, 62104093520840448, 529714436041128492⟩,
   ⟨6, 4, 4, 80037539419451460, 24437190425244828, -4355582894829936, 13406620098852288⟩,
   ⟨6, 8, 7, 1025643474831713892, 51136828913936304, -89674636946957832, -45207691168617516⟩,
   ⟨7, 8, 7, 469861274527248714, -31815014512405740, -19563085757220852, 17135557292512428⟩]
def cert9_232 : List Row :=
  [⟨3, 0, 0, 3073844958982980, -7539572085321222, 847138211490480, 4503044733038442⟩,
   ⟨7, 0, 0, 440986900747848, -194762616847344, 78380077511736, 101867710166768⟩,
   ⟨6, 1, 1, 147176226478120896, 15183590129954505, -933311510276851, -35227672396206942⟩,
   ⟨5, 2, 2, 324604361412240, 46315500347844, 186053719346040, -236723668444536⟩,
   ⟨6, 2, 2, 154223673400871928, 3435660064264428, 18820503525881113, -27222034294189644⟩,
   ⟨7, 2, 2, 5946593557481304, -3535812385529424, 966291763667412, 1454593237420180⟩,
   ⟨3, 4, 3, 1075152982433712, 19001230911936, 278288861064396, 305207271522972⟩,
   ⟨3, 8, 7, 1698630871731612, -92631000695688, 284319889013160, 518575260304920⟩,
   ⟨5, 4, 4, 1068819238796400, 304191807189816, 17417795002608, 276309566177736⟩,
   ⟨6, 4, 4, 1698630871731612, 518575260304920, -92631000695688, 284319889013160⟩,
   ⟨6, 8, 7, 7033622309234976, 258439360915320, -475030772798400, -283039168792380⟩,
   ⟨7, 8, 7, 72107874720053844, -475030772798400, -283039168792380, 258439360915320⟩]
def cert9_233 : List Row :=
  [⟨0, 1, 0, 112412204857126083840, 46429721503940776413, -110051616908304879939, 36341175531330216960⟩,
   ⟨0, 2, 1, 112412204857126083840, -110043665206737830400, 36341175531330216960, 46424280866026479360⟩,
   ⟨0, 8, 7, 1130840899392531048960, -159047125026938213940, -22210740687436116480, 174484720476063214476⟩,
   ⟨6, 1, 1, 116012991148654494720, 13347655215300967680, -13748303713376592640, -7757093609800335360⟩,
   ⟨5, 2, 2, 35447291697388381440, 5040090769909332480, 20324494292084277120, -25851928508182237440⟩,
   ⟨6, 2, 2, 283683099260098352640, 35694751063846855680, 61529511624162527479, -138098642455308849354⟩,
   ⟨7, 2, 2, 1012940383829486380800, -108912422388641948160, 87989480445020340480, -99382867602469359360⟩,
   ⟨3, 4, 3, 118098720094518777600, 0, 33366612942676312320, 34492366422563266560⟩,
   ⟨3, 8, 7, 185594524843855680000, -10105432495579733760, 31088085522824574720, 56673245110142814720⟩,
   ⟨5, 4, 4, 220158033089606653440, 89320754747449559040, -54355207371276698880, 138991360891227102720⟩,
   ⟨6, 4, 4, 185594524843855680000, 56673245110142814720, -10105432495579733760, 31088085522824574720⟩,
   ⟨6, 8, 7, 768492637823520072960, 28237783099663795200, -51895764280148597760, -30907169851548211200⟩,
   ⟨7, 8, 7, 768492637823520072960, -51895764280148597760, -30907169851548211200, 28237783099663795200⟩]
def cert9_234 : List Row :=
  [⟨1, 0, 0, 3760585831160425552824, 2236594534158448410552, -4825455203659129051104, 1372919638949811025920⟩,
   ⟨3, 0, 0, 165210940927852949052, -98047661715441467568, 28139805099798516432, 80795827473917010210⟩,
   ⟨7, 0, 0, 203288009039351614224, -89719288905635628624, 36121162375862445420, 46944366560827924881⟩,
   ⟨1, 2, 1, 498030384653048406852, 155967708983636620224, 200887126447051127160, -475884484226973789660⟩,
   ⟨1, 4, 3, 9334185662825670513636, 3676918735891842944958, -3581011027016287885944, 1093856056087907801304⟩,
   ⟨1, 8, 7, 203288009039351614224, 46944366560827924881, -89719288905635628624, 36121162375862445420⟩,
   ⟨5, 2, 2, 670844120456519564940, 170889376934538748332, 933549750714287657676, -1545915744075670052569⟩,
   ⟨6, 2, 2, 344554878139012776312, 16940667419945967852, 50435553142716231105, -87984211236926078844⟩,
   ⟨7, 2, 2, 7325810714325050105004, -792822477342918567858, 625448179269736980696, -717927965626221693644⟩,
   ⟨3, 4, 3, 498251212719975076824, 0, 140762119232400202152, 145521581295975014592⟩,
   ⟨3, 8, 7, 783024778455267910716, -42619816916847304596, 131166304660317761604, 239093702748175959684⟩,
   ⟨5, 4, 4, 492604323579993087540, 140223079292635100916, 7981357276063928988, 127323154016577143856⟩,
   ⟨6, 4, 4, 783024778455267910716, 239093702748175959684, -42619816916847304596, 131166304660317761604⟩,
   ⟨6, 8, 7, 3242260772350776148896, 119129982064073347752, -218935254924441372240, -130383200086846713468⟩,
   ⟨7, 8, 7, 3242260772350776148896, -218935254924441372240, -130383200086846713468, 119129982064073347752⟩]
def cert9_235 : List Row :=
  [⟨0, 2, 1, 32223373643885941440, -31545087797920490640, 10416826264705771680, 13308465923821640880⟩,
   ⟨0, 8, 7, 309841773988077102354, -43540133798981531586, -6163494414449692320, 47747072874280110726⟩,
   ⟨1, 2, 1, 32223373643885941440, 10416826264705771680, 13308465923821640880, -31545087797920490640⟩,
   ⟨1, 4, 3, 10160584945118823600, 5826095477113159080, -7410444151477086720, 1444269255853707360⟩,
   ⟨1, 8, 7, 13810996043405613360, 3189542129546628240, -6096350967071294160, 2454161515402267440⟩,
   ⟨5, 2, 2, 10160584945118823600, 1444269255853707360, 5826095477113159080, -7410444151477086720⟩,
   ⟨6, 2, 2, 28977193504305834480, 8205203324527513920, 8093411768433208140, -13558865547127546800⟩,
   ⟨7, 2, 2, 318944293453545347544, -22864399243999014240, 32524210897449365406, -37764501424330874466⟩,
   ⟨3, 4, 3, 33468953106477042000, 542628676772360640, 8650542516323011920, 9526981961206432800⟩,
   ⟨3, 8, 7, 53201214459571101693, -2896760158325177760, 8911781307383502240, 16245973716699767040⟩,
   ⟨5, 4, 4, 33468953106477042000, 9526981961206432800, 542628676772360640, 8650542516323011920⟩,
   ⟨6, 4, 4, 53202275263544631840, 16245973716699767040, -2896760158325177760, 8911781307383502240⟩,
   ⟨6, 8, 7, 220287644886090271193, 8094015341696813760, -14875699280405927040, -8860194505075969440⟩,
   ⟨7, 8, 7, 220290799476342893760, -14875699280405927040, -8860194505075969440, 8094015341696813760⟩]
def cert9_236 : List Row :=
  [⟨2, 0, 0, 609046825542249684, -371085719886026911, 104134991750986476, 156076191156013813⟩,
   ⟨3, 0, 0, 680066723915872056, -364349288659425941, 197348978889385222, 281533329653517718⟩,
   ⟨7, 0, 0, 115523222696023800, -85446161963916348, 62668234972729512, 49979726790625338⟩,
   ⟨2, 1, 1, 2717762563108740, 879060667312800, 1122190341351156, -2660623619733408⟩,
   ⟨6, 1, 1, 2805668629840020, 322322244681360, -332647719186304, -187532942360064⟩,
   ⟨3, 4, 3, 2855482067654412, 0, 807270712815588, 833961033076752⟩,
   ⟨3, 8, 7, 4487604706631844, -244671885735396, 751079776042260, 1369869539895780⟩,
   ⟨5, 4, 4, 5936589706585776, 1610082422246256, 253462492408524, 1482682325534256⟩,
   ⟨6, 4, 4, 4487604706631844, 1369869539895780, -244671885735396, 751079776042260⟩,
   ⟨6, 8, 7, 18583490548568388, 683365018756260, -1255591653145116, -747201567215880⟩,
   ⟨7, 8, 7, 18583342506992592, -1255591653145116, -747201567215880, 683365018756260⟩]
def cert9_237 : List Row :=
  [⟨0, 1, 0, 46947664967079755466, 18588694700275311889, -45943837942747090921, 16428085748616791718⟩,
   ⟨0, 8, 7, 388152965936388603510, -27286513738058904214, -47745179774377000374, 62232511681007884062⟩,
   ⟨2, 1, 1, 5491473049173331458, 1775148345478951758, 2268558400465688814, -5376604831059141540⟩,
   ⟨6, 1, 1, 5622751012732405650, 648667584644837184, -549749455240380720, -550209111975531540⟩,
   ⟨3, 4, 3, 28196769070030266342, -10203000550142751540, 22531545774969924924, 12925297578998041650⟩,
   ⟨3, 8, 7, 9066866997870469746, -493257642490344942, 1518951904484772366, 2768420584466358696⟩,
   ⟨5, 4, 4, 397640627183851616124, 116127097917584028664, 2355281110912801680, 84297764851575033436⟩,
   ⟨6, 4, 4, 9066866997870469746, 2768420584466358696, -493257642490344942, 1518951904484772366⟩,
   ⟨6, 8, 7, 37543567019607585468, 1379245999493550492, -2534823031662711972, -1509696580929353208⟩,
   ⟨7, 8, 7, 37543567019607585468, -2534823031662711972, -1509696580929353208, 1379245999493550492⟩]
def cert9_238 : List Row :=
  [⟨1, 0, 0, 706057262541387834, 291585694560684216, -691156866868191570, 228237817507675206⟩,
   ⟨2, 0, 0, 39052252889572019130, -25322927085158064764, 7415621071015994396, 10587281387646888950⟩,
   ⟨3, 0, 0, 43318088906797759956, -17931418052501985108, 4624659967893718830, 17944099155493766838⟩,
   ⟨7, 0, 0, 302639117524513308, -133600169313050286, 53762238442478412, 69887554030250495⟩,
   ⟨1, 4, 3, 3265703611158562266, 4859722086576546897, -8163455535043328663, 922012321453590444⟩,
   ⟨1, 8, 7, 582122214746086476, 80643357663717618, -140446297054789110, 20941096621789344⟩,
   ⟨3, 4, 3, 733341095159199912, 11880045198899724, 189577331436679494, 208749990969170574⟩,
   ⟨3, 8, 7, 1165754604729321222, -63427359960227340, 195327841849506828, 355998642570418848⟩,
   ⟨5, 4, 4, 733341095159199912, 208749990969170574, 11880045198899724, 189577331436679494⟩,
   ⟨6, 4, 4, 1165754604729321222, 355998642570418848, -63427359960227340, 195327841849506828⟩,
   ⟨6, 8, 7, 4826980418739549026, 177395251190350116, -325996494525739884, -194107857148124304⟩,
   ⟨7, 8, 7, 4826922771322443792, -325996494525739884, -194107857148124304, 177395251190350116⟩]
def cert9_239 : List Row :=
  [⟨0, 8, 7, 26900137930716540, -1355278579088437, -4107937597916082, 4325715038236767⟩,
   ⟨1, 4, 3, 403051983348000, 527776658717184, -861774356099544, 93183212269560⟩,
   ⟨1, 8, 7, 1604182203275820, 155904853285195, -261923632163760, -51434245636200⟩,
   ⟨3, 4, 3, 470969250392760, 7639940579880, 121757793178560, 134058594461400⟩,
   ⟨3, 8, 7, 748593862803360, -40726297421880, 125427370937400, 228596647272000⟩,
   ⟨5, 4, 4, 19927226151338100, 5818172054665740, 119953082805360, 4233188808390360⟩,
   ⟨6, 4, 4, 748593862803360, 228596647272000, -40726297421880, 125427370937400⟩,
   ⟨6, 8, 7, 6254163641312160, 290945093736600, -515124497523720, -269503415731200⟩,
   ⟨7, 8, 7, 3099770537008320, -209346403291200, -124645329775680, 113920193843520⟩]
def cert9_240 : List Row :=
  [⟨7, 0, 0, 74438148518894160, -32853178409509920, 13225433211513600, 17189305949623500⟩,
   ⟨4, 1, 1, 140384967759941520, 180710925813085080, -293860108619006160, 31575721792488720⟩,
   ⟨6, 1, 1, 5068734902561556345, 816039286953142560, -88625924982976332, -1023828482202714972⟩,
   ⟨5, 2, 2, 54765316616767680, 7784970913140960, 31404938822298720, -39946819859321760⟩,
   ⟨6, 2, 2, 74438148518894160, 13225433211513600, 17189305949623500, -32853178409509920⟩,
   ⟨7, 2, 2, 1303383383717647428, -77594217808005360, 113122540662571440, -169600084868840832⟩,
   ⟨4, 3, 3, 180376874323393440, 2915606867083680, 46619652070585440, 51349181990789760⟩,
   ⟨5, 3, 3, 5560090664394586110, 1183449538609838139, 1623018302608656417, 33980346012763920⟩,
   ⟨7, 3, 3, 143195372317388160, -95959535290357200, 115452020375963040, 70503190080172080⟩,
   ⟨4, 8, 7, 54675143208507360, 11883940406017680, -11406936144930480, 35182658122901520⟩,
   ⟨6, 8, 7, 1187169603577525463, 43618165767063360, -80164159943424480, -47746819673839440⟩,
   ⟨7, 8, 7, 1187193035352619680, -80164159943424480, -47746819673839440, 43618165767063360⟩]
def cert9_241 : List Row :=
  [⟨0, 1, 0, 32140659207208860, 13274770758599196, -31464433877782752, 10389694732548516⟩,
   ⟨0, 2, 1, 32140659207208860, -31461545697266925, 10389694732548516, 13272794635088367⟩,
   ⟨0, 3, 2, 10135397517604128, -7391724427217592, 1441397666769984, 5811204517294176⟩,
   ⟨0, 8, 7, 239248126442716335, -31127663241845988, -14246345768162508, 20772547387564896⟩,
   ⟨4, 1, 1, 28084447576907568, 36662037426492348, -59820870508429690, 6463482575357808⟩,
   ⟨6, 1, 1, 33170391875795328, 3816738916676532, -3930773542212132, -2217973466667420⟩,
   ⟨5, 2, 2, 10135397517604128, 1441397666769984, 5811204517294176, -7391724427217592⟩,
   ⟨6, 2, 2, 36456048801309942, 16501950661256676, 13833716513185168, -23519398025314347⟩,
   ⟨7, 2, 2, 190132211848016592, -18015190142114088, 16731160258583232, -20221923052835856⟩,
   ⟨4, 3, 3, 33383636625546900, 540524125038744, 8629000114278852, 9503050728873240⟩,
   ⟨5, 3, 3, 33765652621091160, 9540136772308296, 9861714416318688, 0⟩,
   ⟨7, 3, 3, 11510655101563464, 7078129206994692, 14834764435926204, -2210238944239788⟩,
   ⟨4, 8, 7, 10592676366001884, -1776064502580984, 5899011178956588, 12622492700535564⟩,
   ⟨6, 8, 7, 219725337520760148, 8073162768096756, -14837045128436916, -8836543132753644⟩,
   ⟨7, 8, 7, 219725617033784127, -14837045128436916, -8836543132753644, 8073162768096756⟩]
def cert9_242 : List Row :=
  [⟨1, 0, 0, 150111360263733792, 61998893097913464, -146959907511941832, 48532372377596184⟩,
   ⟨7, 0, 0, 64340740775774232, -28397144525606472, 11430404305148136, 14857254279393988⟩,
   ⟨1, 2, 1, 4369142476097687211, 752898958183560284, 1129571298305834389, -2681983434008558770⟩,
   ⟨1, 8, 7, 64340740775774232, 14857254279393988, -28397144525606472, 11430404305148136⟩,
   ⟨5, 2, 2, 2052634869080670336, 745344128118407664, 1200897076611593760, -1843276197083247696⟩,
   ⟨6, 2, 2, 64340740775774232, 11430404305148136, 14857254279393988, -28397144525606472⟩,
   ⟨7, 2, 2, 154932231229988520, -10357206881564928, 17818484207429136, -18363600359090448⟩,
   ⟨4, 3, 3, 5128692488620673049, 330527771583888648, 1240411803105315456, 1334526189488379657⟩,
   ⟨5, 3, 3, 155920254254874648, 40304525463458256, 44386230778411368, 2521162201433568⟩,
   ⟨7, 3, 3, 692348617249084488, -587648843168083496, 641141768752399992, 418002918084303040⟩,
   ⟨4, 8, 7, 47254756397139984, 10273513776758232, -9863195369121864, 30407260334857560⟩,
   ⟨6, 8, 7, 1026232260141638088, 37705489526073072, -69297890779944288, -41275513608604968⟩,
   ⟨7, 8, 7, 3064556866002723168, -266885460877430472, -134865142896956472, 152099574084748488⟩]
def cert9_243 : List Row :=
  [⟨0, 2, 1, 4281316353057882600, -4191038907607828584, 1383898340302770600, 1768179440116349568⟩,
   ⟨0, 3, 2, 2434288617768939624, -4589525726002083460, 476091528201129456, 2883500889784575636⟩,
   ⟨0, 8, 7, 31649011762374528900, -4117285484796084200, -1884846665139641280, 2749039711365073896⟩,
   ⟨1, 2, 1, 4281316353057882600, 1383898340302770600, 1768179440116349568, -4191038907607828584⟩,
   ⟨1, 8, 7, 1834980576183276984, 423747384365435130, -809904582407494728, 326035774277391024⟩,
   ⟨5, 2, 2, 1491407798144473440, 254057811013158768, 729345271057638480, -885084955054245792⟩,
   ⟨6, 2, 2, 1834980576183276984, 326035774277391024, 423747384365435130, -809904582407494728⟩,
   ⟨7, 2, 2, 12946578655099131504, -793282552755373296, 1210053259537463880, -1649052027815903832⟩,
   ⟨4, 3, 3, 23527679884904713350, 1334947225455697392, 5756343271465037685, 6213828226843460307⟩,
   ⟨5, 3, 3, 4446774171154687680, 1149359976954488376, 1265840159215545144, 71977963264232256⟩,
   ⟨7, 3, 3, 3883150119831377472, 632552100889905504, 5405362046321984208, 281334647865503232⟩,
   ⟨4, 8, 7, 1347756862985772624, 292950840905198784, -281202042922127712, 867242959923069576⟩,
   ⟨6, 8, 7, 29266912307428857810, 1075355999591111568, -1976344076068750080, -1177114191602984712⟩,
   ⟨7, 8, 7, 29268087218087553066, -1976344076068750080, -1177114191602984712, 1075355999591111568⟩]
def cert9_244 : List Row :=
  [⟨2, 0, 0, 1580560413684072489900, -974142258807229906448, 273519370885947099144, 410581921062029005484⟩,
   ⟨7, 0, 0, 34307663244461327952, -15143927917073706828, 6096044571086612604, 7922978494503483719⟩,
   ⟨2, 1, 1, 80037947545953283656, 25870047690139052400, 33058499538181739160, -78353077773313458192⟩,
   ⟨4, 1, 1, 25239879861789511380, 14471849405403311166, -18407533933368171900, 3588639948811596756⟩,
   ⟨6, 1, 1, 943936489588068717510, 146271902978270831916, -133110361157854085852, -17790632796141779112⟩,
   ⟨4, 3, 3, 1925534310229932220896, -288079564393602283764, 869869175283718607079, 698514163871697145407⟩,
   ⟨5, 3, 3, 744573139250009798652, 616124732543229099920, 347472534892525113980, -282998421693436510908⟩,
   ⟨7, 3, 3, 179670797880796505976, 211510856576352262776, 400839805594800681648, -76882205496616588992⟩,
   ⟨4, 8, 7, 25193446442858492568, 5478278214873927540, -5260243030328273988, 16211896552487139504⟩,
   ⟨6, 8, 7, 547150995321541399250, 20104722776336635008, -36947734777967826120, -22002807227741342772⟩,
   ⟨7, 8, 7, 547151508646440958260, -36947734777967826120, -22002807227741342772, 20104722776336635008⟩]
def cert9_245 : List Row :=
  [⟨0, 1, 0, 1428012612156238416, 589771191210350688, -1397946853084308912, 461636987078592864⟩,
   ⟨0, 3, 2, 488984624020403280, -541294607055144096, 70504759742476752, 380746378491996888⟩,
   ⟨0, 8, 7, 10466485184679881280, -1178055435266645936, -898533515585081376, 909461475985764240⟩,
   ⟨2, 1, 1, 1428012612156238416, 461636987078592864, 589771191210350688, -1397946853084308912⟩,
   ⟨4, 1, 1, 2142545901096319488, 2998500008462369958, -4971635459930908219, 550669354810044624⟩,
   ⟨6, 1, 1, 1473721441446404304, 169577537791307184, -174617554335784560, -98573531126971824⟩,
   ⟨4, 3, 3, 11592082807877233200, 692122649336650224, 2823629646271873824, 3044151226818650256⟩,
   ⟨5, 3, 3, 6007359603652678656, 4716164963024667131, 2729261240817033971, -2119804689687308156⟩,
   ⟨7, 3, 3, 470623431672047808, 262104633975769200, 560820708887836320, -78917190966838224⟩,
   ⟨4, 8, 7, 449544117193573248, 97719746535967248, -93802949429211792, 289285855276960080⟩,
   ⟨6, 8, 7, 9762274310023220832, 358697026523937024, -659227824374188608, -392629968101691936⟩,
   ⟨7, 8, 7, 9762274310023220832, -659227824374188608, -392629968101691936, 358697026523937024⟩]
def cert9_246 : List Row :=
  [⟨1, 0, 0, 768983068317890160, 317558627756942040, -752697054900476280, 248538726500533560⟩,
   ⟨2, 0, 0, 17115203827121699796, -10533666236822613381, 2957445624930375600, 4438584723810935103⟩,
   ⟨7, 0, 0, 329614749817659180, -145511989446893580, 58535236630704960, 76109575988747595⟩,
   ⟨1, 8, 7, 329614749817659180, 76109575988747595, -145511989446893580, 58535236630704960⟩,
   ⟨4, 3, 3, 51840633166488924324, 307664036081144820, 10992436841210425521, 15139131603966882909⟩,
   ⟨5, 3, 3, 6356147801800682340, 5231753737731649650, 2958110535687990870, -2397938453829221940⟩,
   ⟨7, 3, 3, 2901624723869239620, 3541145786977687560, 6683402259818716320, -1294194173356663740⟩,
   ⟨4, 8, 7, 253377324689765220, -42500645600642460, 141145449617586960, 301999335762044340⟩,
   ⟨6, 8, 7, 5256723881535264180, 193173024572182440, -354987886663630080, -211364130656436660⟩,
   ⟨7, 8, 7, 32862302153845496108, -2804498716314662640, -1371683579352184980, 1611303774695563320⟩]
def cert9_247 : List Row :=
  [⟨0, 3, 2, 13501576412292690, -29139986476499626, 3161056898200086, 17813602936084467⟩,
   ⟨0, 8, 7, 103336480046062797, -13449738421874042, -6105082946223474, 9086050415553534⟩,
   ⟨1, 8, 7, 6213341833663860, 1434900577606380, -2742387456724470, 1104138036832752⟩,
   ⟨4, 3, 3, 140491694249004936, 968173083412362, 30398980642746255, 40931513134753911⟩,
   ⟨5, 3, 3, 33784982086135248, 23505272300853111, 14416154986804815, -9881830199534760⟩,
   ⟨7, 3, 3, 12978752685744096, 13190139707665608, 25456230807368490, -4677417473877036⟩,
   ⟨4, 8, 7, 4563291681965844, 991975315619016, -952267749238656, 2936329918584498⟩,
   ⟨6, 8, 7, 99102545709290604, 3641295375186822, -6692041084762818, -3985568898753168⟩,
   ⟨7, 8, 7, 99102395910711297, -6692041084762818, -3985568898753168, 3641295375186822⟩]
def cert9_248 : List Row :=
  [⟨3, 0, 0, 83442124184368950, -201842030071037290, 22599589015883880, 120841739529419145⟩,
   ⟨7, 0, 0, 14990189824119510, -6618762100991040, 2667099859774350, 3463601110414445⟩,
   ⟨4, 1, 1, 11027641461026190, 6324341986600365, -8044844066829570, 1567601550234720⟩,
   ⟨6, 1, 1, 3998320662016320486, 411267810796454150, -32069471682056122, -947391763482845188⟩,
   ⟨5, 2, 2, 11027641461026190, 1567601550234720, 6324341986600365, -8044844066829570⟩,
   ⟨6, 2, 2, 4213344513675102960, 91225701326159400, 512877999539334275, -742531487083055670⟩,
   ⟨7, 2, 2, 202198827736525620, -120237216127378350, 32854315823669340, 49466537807406720⟩,
   ⟨3, 8, 7, 57761762677398780, -3146089222346070, 9672639467440950, 17635517440140600⟩,
   ⟨4, 8, 7, 11016755339149560, 2393526883918170, -2296971715968930, 7086865341686130⟩,
   ⟨6, 8, 7, 239157211507684470, 8789765835244680, -16155004864918920, -9623331738940920⟩,
   ⟨7, 8, 7, 2043603984268556864, -16155004864918920, -9623331738940920, 8789765835244680⟩]
def cert9_249 : List Row :=
  [⟨0, 1, 0, 773638570040880319776, 319528160355796897428, -757353558561329564604, 250076887041355247412⟩,
   ⟨0, 2, 1, 773638570040880319776, -757353558561329564604, 250076887041355247412, 319528160355796897428⟩,
   ⟨0, 8, 7, 5796871098519161150028, -810254769423065327460, -124593262430848634808, 885565712432078367228⟩,
   ⟨4, 1, 1, 483667713078720841440, 588110312817418677090, -942637417972181923145, 98945087384572048620⟩,
   ⟨6, 1, 1, 792048962207356570332, 91333926816528044880, -77479289520160433400, -77461509630244068252⟩,
   ⟨5, 2, 2, 243959237226285916104, 34695403646027005728, 139880859386559661188, -177928829128424917620⟩,
   ⟨6, 2, 2, 2264473568677777901136, 366628168494647953740, 554357338025115581369, -1277336822575184653296⟩,
   ⟨7, 2, 2, 5494562573864050813896, -1411182649350930694680, 606738743395960675500, 38666691068410945116⟩,
   ⟨3, 8, 7, 1277296350120954469152, -69534414095224653036, 213965689265245916460, 390036077411462531280⟩,
   ⟨4, 8, 7, 243557138177408119680, 52949701461230819784, -50836808322407119320, 156703743619804092096⟩,
   ⟨6, 8, 7, 5288837511250290493188, 194332829102031347244, -357150119485385609460, -212710396856354308296⟩,
   ⟨7, 8, 7, 5288837511250290493188, -357150119485385609460, -212710396856354308296, 194332829102031347244⟩]
def cert9_250 : List Row :=
  [⟨1, 0, 0, 7265798693144992, 3000986071347264, -7113066252099808, 2348777269046208⟩,
   ⟨3, 0, 0, 4503543058926912, -2251083545494784, 660464609925120, 2011227316416864⟩,
   ⟨7, 0, 0, 3114503426178144, -1374591969406656, 553139110812288, 719115243254408⟩,
   ⟨1, 2, 1, 173378492219296672, 29935972861514356, 44925707211214965, -106630661813119483⟩,
   ⟨1, 8, 7, 3114503426178144, 719115243254408, -1374591969406656, 553139110812288⟩,
   ⟨5, 2, 2, 45222562228747904, 12908643204192736, 67792244452445150, -114048809370299639⟩,
   ⟨6, 2, 2, 3114503426178144, 553139110812288, 719115243254408, -1374591969406656⟩,
   ⟨7, 2, 2, 216630010897144768, -18395315354351936, 18069898937170080, -24696958759133408⟩,
   ⟨3, 8, 7, 130015375983317440, -5015403131618880, 21135595971217728, 36211348207082048⟩,
   ⟨4, 8, 7, 2287546695834400, 497292759964000, -477460874258368, 1471597708989408⟩,
   ⟨6, 8, 7, 49671754554149728, 1824828335190432, -3353921847276000, -1997905445023488⟩,
   ⟨7, 8, 7, 49671754554149728, -3353921847276000, -1997905445023488, 1824828335190432⟩]
def cert9_251 : List Row :=
  [⟨0, 2, 1, 272976980905824297564, -267234855624799065696, 88247905282087943700, 112742172570079380636⟩,
   ⟨0, 8, 7, 2091286396741721983500, -292463841958914822147, -44609676806356826472, 319773886108136219661⟩,
   ⟨1, 2, 1, 272976980905824297564, 88247905282087943700, 112742172570079380636, -267234855624799065696⟩,
   ⟨1, 8, 7, 117006623188730227260, 27017805551758586796, -51640654328014187436, 20785146955268887884⟩,
   ⟨5, 2, 2, 86074169413559128956, 12244096286005226412, 49352810442251659770, -62778646079148556788⟩,
   ⟨6, 2, 2, 347121366617408103252, 18265152275823978756, 54369589428556193862, -106993972573073164656⟩,
   ⟨7, 2, 2, 2161791226137269082912, -204234988638676337496, 207482621591277193071, -226212474078629601969⟩,
   ⟨3, 8, 7, 450694315608509740152, -24536284073526577044, 75492907515270244692, 137618640738541067952⟩,
   ⟨4, 8, 7, 85929894909010756296, 18683339245529406756, -17938130065514334060, 55295608443239628156⟩,
   ⟨6, 8, 7, 1866075883521228475972, 68570236904590373568, -126018970572851906088, -75051597266063457732⟩,
   ⟨7, 8, 7, 1866171479732593907412, -126018970572851906088, -75051597266063457732, 68570236904590373568⟩]
def cert9_252 : List Row :=
  [⟨2, 0, 0, 6770678329527676740, -4127115691136429525, 1158184405701296820, 1735979620359491855⟩,
   ⟨3, 0, 0, 7356255077558192124, -3675406342701384971, 2121863733296944359, 2905056437901455700⟩,
   ⟨7, 0, 0, 1034267618733547968, -763033449834183528, 559309675083329940, 446406907818213727⟩,
   ⟨2, 1, 1, 42530420185705452, 13747043735660004, 17561473036533888, -41627917900597644⟩,
   ⟨4, 1, 1, 13408605378744576, 7691780838987000, -9782480126079276, 1901701243620024⟩,
   ⟨6, 1, 1, 43884173613367164, 5044343129263284, -5202434515940332, -2933132426600376⟩,
   ⟨3, 8, 7, 124932102038495136, -16116112234068000, 17029990598399856, 44270960306984796⟩,
   ⟨4, 8, 7, 148880644818320184, -66099183277232028, 180967824276349572, 341709927698943804⟩,
   ⟨6, 8, 7, 290744809804597016, 10678075505943912, -19629424701094824, -11700297481933368⟩,
   ⟨7, 8, 7, 290734664702586720, -19629424701094824, -11700297481933368, 10678075505943912⟩]
def cert9_253 : List Row :=
  [⟨0, 1, 0, 63711418439906972, 25254928022754262, -62734425281796198, 22666039815926052⟩,
   ⟨0, 8, 7, 47225317406481326, 11838390366181488, -28509811278771068, 7674021882588320⟩,
   ⟨2, 1, 1, 1443335289286324, 466492344879834, 596092067800460, -1412845593542544⟩,
   ⟨4, 1, 1, 98109665553591972, 50177668998486366, -75512897824090542, 36599297961293289⟩,
   ⟨6, 1, 1, 1477812099088906, 170507760044062, -144574766081770, -144474250601296⟩,
   ⟨3, 8, 7, 2383121526558066, -129698474971618, 399277051819338, 727765583791918⟩,
   ⟨4, 8, 7, 454296466582322, 98739706985626, -94752592926824, 292466543019182⟩,
   ⟨6, 8, 7, 9867169151050526, 362559338069718, -666317120062146, -396835116911352⟩,
   ⟨7, 8, 7, 9867169151050526, -666317120062146, -396835116911352, 362559338069718⟩]
def cert9_254 : List Row :=
  [⟨1, 0, 0, 3674473589367504, 1517150756963100, -3596823230421540, 1188197001984468⟩,
   ⟨2, 0, 0, 612177726199467744, -373133990706160233, 104712241589188548, 156948276521597511⟩,
   ⟨3, 0, 0, 674166858729847536, -340098107294395759, 199186434238663182, 266296368512394606⟩,
   ⟨7, 0, 0, 97697337464032404, -72113741843005548, 52865243431079604, 42187586525453460⟩,
   ⟨1, 8, 7, 1574983695602100, 363589259341322, -694457927177112, 279834312427908⟩,
   ⟨3, 8, 7, 15458281834695588, -2440858452905208, 1921006105333560, 5772498382020720⟩,
   ⟨4, 8, 7, 10116523179658140, -4412056449281628, 12107595591121632, 22902460585722816⟩,
   ⟨6, 8, 7, 25116308342722360, 923432300996208, -1696587087913704, -1009454666297532⟩,
   ⟨7, 8, 7, 25117693467351072, -1696587087913704, -1009454666297532, 923432300996208⟩]
def cert9_255 : List Row :=
  [⟨0, 8, 7, 4585826314299888, -31466263870273, -996553109289956, 746154037172887⟩,
   ⟨1, 8, 7, 85473004419936, 9083879678412, -16917916451184, -2060456236272⟩,
   ⟨3, 8, 7, 28846387307808, -1570751390880, 4829652892512, 8805447502992⟩,
   ⟨4, 8, 7, 1825339817695968, 345934420130219, -359300571894193, 730122205337280⟩,
   ⟨6, 8, 7, 2594881297733760, 143315884887552, -248030884334016, -118471613728608⟩,
   ⟨7, 8, 7, 119441783705328, -8066270377872, -4804651313280, 4388864180400⟩]

/-- The certificates of the masks 1 to 32. -/
def block9_0 : List (List Row) :=
  [cert9_1, cert9_2, cert9_3, cert9_4, cert9_5, cert9_6, cert9_7, cert9_8,
   cert9_9, cert9_10, cert9_11, cert9_12, cert9_13, cert9_14, cert9_15, cert9_16,
   cert9_17, cert9_18, cert9_19, cert9_20, cert9_21, cert9_22, cert9_23, cert9_24,
   cert9_25, cert9_26, cert9_27, cert9_28, cert9_29, cert9_30, cert9_31, cert9_32]

theorem check9_0 : splitsCheck planes9 9 1 block9_0 = true := by decide +kernel

/-- The certificates of the masks 33 to 64. -/
def block9_1 : List (List Row) :=
  [cert9_33, cert9_34, cert9_35, cert9_36, cert9_37, cert9_38, cert9_39, cert9_40,
   cert9_41, cert9_42, cert9_43, cert9_44, cert9_45, cert9_46, cert9_47, cert9_48,
   cert9_49, cert9_50, cert9_51, cert9_52, cert9_53, cert9_54, cert9_55, cert9_56,
   cert9_57, cert9_58, cert9_59, cert9_60, cert9_61, cert9_62, cert9_63, cert9_64]

theorem check9_1 : splitsCheck planes9 9 33 block9_1 = true := by decide +kernel

/-- The certificates of the masks 65 to 96. -/
def block9_2 : List (List Row) :=
  [cert9_65, cert9_66, cert9_67, cert9_68, cert9_69, cert9_70, cert9_71, cert9_72,
   cert9_73, cert9_74, cert9_75, cert9_76, cert9_77, cert9_78, cert9_79, cert9_80,
   cert9_81, cert9_82, cert9_83, cert9_84, cert9_85, cert9_86, cert9_87, cert9_88,
   cert9_89, cert9_90, cert9_91, cert9_92, cert9_93, cert9_94, cert9_95, cert9_96]

theorem check9_2 : splitsCheck planes9 9 65 block9_2 = true := by decide +kernel

/-- The certificates of the masks 97 to 128. -/
def block9_3 : List (List Row) :=
  [cert9_97, cert9_98, cert9_99, cert9_100, cert9_101, cert9_102, cert9_103, cert9_104,
   cert9_105, cert9_106, cert9_107, cert9_108, cert9_109, cert9_110, cert9_111, cert9_112,
   cert9_113, cert9_114, cert9_115, cert9_116, cert9_117, cert9_118, cert9_119, cert9_120,
   cert9_121, cert9_122, cert9_123, cert9_124, cert9_125, cert9_126, cert9_127, cert9_128]

theorem check9_3 : splitsCheck planes9 9 97 block9_3 = true := by decide +kernel

/-- The certificates of the masks 129 to 160. -/
def block9_4 : List (List Row) :=
  [cert9_129, cert9_130, cert9_131, cert9_132, cert9_133, cert9_134, cert9_135, cert9_136,
   cert9_137, cert9_138, cert9_139, cert9_140, cert9_141, cert9_142, cert9_143, cert9_144,
   cert9_145, cert9_146, cert9_147, cert9_148, cert9_149, cert9_150, cert9_151, cert9_152,
   cert9_153, cert9_154, cert9_155, cert9_156, cert9_157, cert9_158, cert9_159, cert9_160]

theorem check9_4 : splitsCheck planes9 9 129 block9_4 = true := by decide +kernel

/-- The certificates of the masks 161 to 192. -/
def block9_5 : List (List Row) :=
  [cert9_161, cert9_162, cert9_163, cert9_164, cert9_165, cert9_166, cert9_167, cert9_168,
   cert9_169, cert9_170, cert9_171, cert9_172, cert9_173, cert9_174, cert9_175, cert9_176,
   cert9_177, cert9_178, cert9_179, cert9_180, cert9_181, cert9_182, cert9_183, cert9_184,
   cert9_185, cert9_186, cert9_187, cert9_188, cert9_189, cert9_190, cert9_191, cert9_192]

theorem check9_5 : splitsCheck planes9 9 161 block9_5 = true := by decide +kernel

/-- The certificates of the masks 193 to 224. -/
def block9_6 : List (List Row) :=
  [cert9_193, cert9_194, cert9_195, cert9_196, cert9_197, cert9_198, cert9_199, cert9_200,
   cert9_201, cert9_202, cert9_203, cert9_204, cert9_205, cert9_206, cert9_207, cert9_208,
   cert9_209, cert9_210, cert9_211, cert9_212, cert9_213, cert9_214, cert9_215, cert9_216,
   cert9_217, cert9_218, cert9_219, cert9_220, cert9_221, cert9_222, cert9_223, cert9_224]

theorem check9_6 : splitsCheck planes9 9 193 block9_6 = true := by decide +kernel

/-- The certificates of the masks 225 to 255. -/
def block9_7 : List (List Row) :=
  [cert9_225, cert9_226, cert9_227, cert9_228, cert9_229, cert9_230, cert9_231, cert9_232,
   cert9_233, cert9_234, cert9_235, cert9_236, cert9_237, cert9_238, cert9_239, cert9_240,
   cert9_241, cert9_242, cert9_243, cert9_244, cert9_245, cert9_246, cert9_247, cert9_248,
   cert9_249, cert9_250, cert9_251, cert9_252, cert9_253, cert9_254, cert9_255]

theorem check9_7 : splitsCheck planes9 9 225 block9_7 = true := by decide +kernel

/-- The certificates of the masks 1, ..., 255. -/
def certs9 : List (List Row) :=
  block9_0 ++ (block9_1 ++ (block9_2 ++ (block9_3 ++ (block9_4 ++ (block9_5 ++ (block9_6 ++ (block9_7)))))))

theorem splits9 : splitsCheck planes9 9 1 certs9 = true :=
  splitsCheck_append (splitsCheck_append (splitsCheck_append (splitsCheck_append (splitsCheck_append (splitsCheck_append (splitsCheck_append (check9_7) _ _ check9_6 rfl) _ _ check9_5 rfl) _ _ check9_4 rfl) _ _ check9_3 rfl) _ _ check9_2 rfl) _ _ check9_1 rfl) _ _ check9_0 rfl

/-- **The nine polytopes form a lock.** -/
theorem lock9 : IsLock (bodies planes9 9) :=
  isLock_of_checks (n := 8) (I := inner9) (C := certs9) (by decide +kernel) (by decide +kernel) splits9

end GF96

#print axioms GF96.isLock_of_checks
#print axioms GF96.lock9
