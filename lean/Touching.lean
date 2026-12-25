import Mathlib

/-!
# Which bodies touch, and the removal of a body

The eight bodies: 20 pairs share a disc, the other 8 pairs have no common point, and without any one
body some group of the other seven can be translated to infinity. The nine bodies: 24 pairs share a
disc, the other 12 pairs have no common point. List `i` of the planes holds, for the other bodies `j` in increasing order, the half-space of body `i`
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

/-! ## Pairs that touch, pairs that are apart, and translations of a group -/

/-- Multipliers which show that two polytopes have no common point: integers `l ≥ 0` on half-spaces of
the two lists with `∑ l (a, b, c) = 0` and `∑ l h < 0`. -/
def apartCheck (A B : List HS) (M : List (ℤ × HS)) : Bool :=
  M.all (fun t => decide (0 ≤ t.1) && (A.any (fun s => s.eqb t.2) || B.any (fun s => s.eqb t.2))) &&
  decide ((M.map fun t => t.1 * t.2.a).sum = 0) && decide ((M.map fun t => t.1 * t.2.b).sum = 0) &&
  decide ((M.map fun t => t.1 * t.2.c).sum = 0) && decide ((M.map fun t => t.1 * t.2.h).sum < 0)

theorem apart_of_check {A B : List HS} {M : List (ℤ × HS)} (h : apartCheck A B M = true) :
    poly A ∩ poly B = ∅ := by
  simp only [apartCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq, HS.eqb_iff] at h
  obtain ⟨⟨⟨⟨hM, ha⟩, hb⟩, hc⟩, hh⟩ := h
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hxA, hxB⟩ := hx
  have key : ∀ L : List (ℤ × HS),
      (∀ t ∈ L, 0 ≤ t.1 ∧ ((∃ s ∈ A, s = t.2) ∨ ∃ s ∈ B, s = t.2)) →
      (((L.map fun t => t.1 * t.2.a).sum : ℤ) : ℝ) * x 0 + (((L.map fun t => t.1 * t.2.b).sum : ℤ) : ℝ) * x 1 +
        (((L.map fun t => t.1 * t.2.c).sum : ℤ) : ℝ) * x 2 ≤ (((L.map fun t => t.1 * t.2.h).sum : ℤ) : ℝ) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons t L ih =>
      intro hL
      have h1 := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
      obtain ⟨h0, hmem⟩ := hL t (List.mem_cons_self ..)
      have h2 : t.2.vec ⬝ᵥ x ≤ (t.2.h : ℝ) := by
        rcases hmem with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
        · rw [← he]; exact hxA s hs
        · rw [← he]; exact hxB s hs
      rw [dot3] at h2
      simp only [HS.vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
      have h3 : (0 : ℝ) ≤ t.1 := by exact_mod_cast h0
      simp only [List.map_cons, List.sum_cons]
      push_cast at h1 ⊢
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have h1 := key M hM
  have h2 : (((M.map fun t => t.1 * t.2.h).sum : ℤ) : ℝ) < 0 := by exact_mod_cast hh
  rw [ha, hb, hc] at h1
  simp only [Int.cast_zero, zero_mul, add_zero] at h1
  linarith

/-- A row whose mark is checked for the split of its first body alone gives a disc in both bodies. -/
theorem touch_of_check {P : List (List HS)} {n : ℕ} {r : Row} (h : r.check P (n + 1) (2 ^ r.i) = true) :
    ∃ N p : V, ∃ ρ > 0, N ≠ 0 ∧ disc N p ρ ⊆
      bodies P (n + 1) (Fin.ofNat (n + 1) r.i) ∩ bodies P (n + 1) (Fin.ofNat (n + 1) r.j) := by
  obtain ⟨-, hv⟩ := Row.valid_of_check h
  obtain ⟨ρ, hρ, hd⟩ := hv.disc_subset
  exact ⟨_, _, ρ, hρ, hv.normal_ne, hd⟩

/-- The pair `i < j` is in the list `T` of the pairs that touch, or the list `A` holds multipliers
which show that the two bodies have no common point. -/
def pairOK (P : List (List HS)) (T : List Row) (A : List (ℕ × ℕ × List (ℤ × HS))) (i j : ℕ) : Bool :=
  decide (¬ i < j) || T.any (fun r => decide (r.i = i) && decide (r.j = j)) ||
    A.any (fun t => decide (t.1 = i) && decide (t.2.1 = j) && apartCheck (P.getD i []) (P.getD j []) t.2.2)

theorem apart_of_pairOK {P : List (List HS)} {T : List Row} {A : List (ℕ × ℕ × List (ℤ × HS))} {n : ℕ}
    {i j : Fin n} (h : pairOK P T A i j = true) (hij : i < j)
    (hT : ∀ r ∈ T, ¬ (r.i = i.val ∧ r.j = j.val)) : bodies P n i ∩ bodies P n j = ∅ := by
  simp only [pairOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (h1 | ⟨r, hr, h2, h3⟩) | ⟨t, -, -, h4⟩
  · exact absurd (Fin.lt_def.1 hij) h1
  · exact absurd ⟨h2, h3⟩ (hT r hr)
  · exact apart_of_check h4

/-- A translate of a set on one side of a plane, in a direction that does not cross the plane, stays on
that side. -/
theorem translate_disjoint {A B : Set V} {N v : V} {h t : ℝ} (hN : N ≠ 0) (hA : ∀ x ∈ A, N ⬝ᵥ x ≤ h)
    (hB : ∀ x ∈ B, h ≤ N ⬝ᵥ x) (hv : N ⬝ᵥ v ≤ 0) (ht : 0 ≤ t) :
    Disjoint (interior ((fun x => x + t • v) '' A)) (interior B) := by
  refine disjoint_interior hN (fun y hy => ?_) hB
  obtain ⟨x, hx, rfl⟩ := hy
  show N ⬝ᵥ (x + t • v) ≤ h
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  nlinarith [hA x hx, mul_nonneg ht (neg_nonneg.2 hv)]

/-- Without the body `d`, the group `S` can be translated along `v`: `v ≠ 0`, the group is not empty,
some other body is left, and every body `a` of `S` and every remaining body `b` outside `S` have a
common plane, with normal `N` out of `a`, such that `N · v ≤ 0`. -/
def moveCheck (P : List (List HS)) (n d : ℕ) (S : List ℕ) (v : ℤ × ℤ × ℤ) : Bool :=
  decide (¬ (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0)) && decide (∃ a ∈ S, a < n) &&
  decide (∃ b ∈ List.range n, b ∉ S ∧ b ≠ d) &&
  decide (∀ a ∈ S, a ≠ d ∧ ∀ b ∈ List.range n, b ∈ S ∨ b = d ∨ ∃ q ∈ P.getD a [], q.nonzero = true ∧
    (∃ s ∈ P.getD b [], s.eqb q.neg = true) ∧ q.a * v.1 + q.b * v.2.1 + q.c * v.2.2 ≤ 0)

/-- The check gives a group `G` of the bodies other than `d`, with a body other than `d` left outside,
and a vector `u ≠ 0` such that for every `t ≥ 0` the translates by `t u` of the bodies of `G` have
interiors disjoint from the interiors of the remaining bodies outside `G`. -/
theorem moves_of_check {P : List (List HS)} {n d : ℕ} {S : List ℕ} {v : ℤ × ℤ × ℤ}
    (h : moveCheck P n d S v = true) :
    ∃ (G : Set (Fin n)) (u : V), (∀ a ∈ G, a.val ≠ d) ∧ G.Nonempty ∧ (∃ b, b ∉ G ∧ b.val ≠ d) ∧ u ≠ 0 ∧
      ∀ t : ℝ, 0 ≤ t → ∀ a ∈ G, ∀ b ∉ G, b.val ≠ d →
        Disjoint (interior ((fun x => x + t • u) '' bodies P n a)) (interior (bodies P n b)) := by
  simp only [moveCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv, a0, ha0, ha0n⟩, b0, hb0r, hb0S, hb0d⟩, hall⟩ := h
  refine ⟨{a | a.val ∈ S}, ![(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ)], fun a ha => (hall a.val ha).1,
    ⟨⟨a0, ha0n⟩, ha0⟩, ⟨⟨b0, List.mem_range.1 hb0r⟩, hb0S, hb0d⟩, ?_, ?_⟩
  · intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    have h2 := congrFun hu 2
    simp at h0 h1 h2
    exact hv ⟨h0, h1, h2⟩
  · intro t ht a ha b hb hbd
    obtain ⟨-, hab⟩ := hall a.val ha
    rcases hab b.val (List.mem_range.2 b.2) with h1 | h1 | ⟨q, hq, hq0, ⟨s, hs, hsq⟩, hqv⟩
    · exact absurd h1 hb
    · exact absurd h1 hbd
    · rw [HS.eqb_iff] at hsq
      refine translate_disjoint (N := q.vec) (h := q.h) (HS.vec_ne hq0) (fun x hx => hx q hq)
        (fun x hx => ?_) ?_ ht
      · have := hx _ hs
        rw [hsq, HS.vec_neg, neg_dotProduct] at this
        simp only [HS.neg, Int.cast_neg] at this; linarith
      · rw [dot3]
        simp only [HS.vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact_mod_cast hqv

/-! ## The data -/

/-- The half-spaces `(a, b, c, h)`, for `a x + b y + c z ≤ h`, of the 8 bodies. -/
def planes8 : List (List HS) :=
  [[⟨4, 5, 18, -1⟩, ⟨15, 11, -19, 9⟩, ⟨-14, -9, 3, -1⟩, ⟨-1, 0, 11, -1⟩, ⟨2, 2, 20, 1⟩, ⟨15, 14, 8, 3⟩, ⟨18, 9, 16, 1⟩],
   [⟨-4, -5, -18, 1⟩, ⟨-7, -13, 16, -3⟩, ⟨-1, -20, 9, 6⟩, ⟨4, 6, 19, 2⟩, ⟨-2, -18, 20, 4⟩, ⟨-10, -13, -7, -3⟩, ⟨9, -13, -17, 13⟩],
   [⟨-15, -11, 19, -9⟩, ⟨7, 13, -16, 3⟩, ⟨2, -19, 12, 10⟩, ⟨-11, -4, 4, -3⟩, ⟨-4, -20, 19, 4⟩, ⟨-12, 6, 5, -7⟩, ⟨-16, 9, 7, -17⟩],
   [⟨14, 9, -3, 1⟩, ⟨1, 20, -9, -6⟩, ⟨-2, 19, -12, -10⟩, ⟨-20, -8, 2, -3⟩, ⟨-5, 17, -7, -12⟩, ⟨16, 17, -4, -2⟩, ⟨19, -17, 8, 19⟩],
   [⟨1, 0, -11, 1⟩, ⟨-4, -6, -19, -2⟩, ⟨11, 4, -4, 3⟩, ⟨20, 8, -2, 3⟩, ⟨0, 4, 16, 2⟩, ⟨16, 8, -1, 2⟩, ⟨-5, -6, -13, -1⟩],
   [⟨-2, -2, -20, -1⟩, ⟨2, 18, -20, -4⟩, ⟨4, 20, -19, -4⟩, ⟨5, -17, 7, 12⟩, ⟨0, -4, -16, -2⟩, ⟨-2, 10, 12, 1⟩, ⟨-2, -9, -13, 1⟩],
   [⟨-15, -14, -8, -3⟩, ⟨10, 13, 7, 3⟩, ⟨12, -6, -5, 7⟩, ⟨-16, -17, 4, 2⟩, ⟨-16, -8, 1, -2⟩, ⟨2, -10, -12, -1⟩, ⟨13, -19, -7, 12⟩],
   [⟨-18, -9, -16, -1⟩, ⟨-9, 13, 17, -13⟩, ⟨16, -9, -7, 17⟩, ⟨-19, 17, -8, -19⟩, ⟨5, 6, 13, 1⟩, ⟨2, 9, 13, -1⟩, ⟨-13, 19, 7, -12⟩]]

/-- A mark `(x, y, z) / w` on the common plane of each pair `i < j` that touches: rows `(i, j, k, w, x, y, z)`. -/
def touch8 : List Row :=
  [⟨0, 1, 0, 1261288818198, -370967299470, 741934598940, -193727367501⟩,
   ⟨0, 2, 1, 35498786686002, 20861534369029, -20699975310426, -12329778581751⟩,
   ⟨0, 3, 2, 74222593451550, 34733700862092, -49929836549380, -12439770108894⟩,
   ⟨0, 6, 5, 3140856468846, 24731153298, 915052672026, -469891912662⟩,
   ⟨0, 7, 6, 25248694762566, 14135623459039, -20145890523912, -2992469549058⟩,
   ⟨1, 2, 1, 6006526981000, 5549508623750, -1762785092250, -130576673500⟩,
   ⟨1, 4, 3, 6493570609808750, -614036807133750, 2840892667603655, -84319345129970⟩,
   ⟨1, 6, 5, 218389486428750, -7638735399750, 72655874443250, -30424364925500⟩,
   ⟨1, 7, 6, 262220541316500, 206768162487250, -83830513705000, -26950405680250⟩,
   ⟨2, 3, 2, 23059029759104, 10602327716864, -21322153846528, -16311273410560⟩,
   ⟨2, 5, 4, 101387066472320, 103657598119499, -23188866717327, 18757964422144⟩,
   ⟨2, 7, 6, 45031370954880, 37345449381512, -15495709740032, -4077818352640⟩,
   ⟨3, 4, 3, 28141392564740, 10931172027067, -15371009996890, 5615591436000⟩,
   ⟨3, 5, 4, 2190080660040, 898494629760, -1027322903880, 617715057960⟩,
   ⟨3, 6, 5, 15555922341960, 6345618322680, -6020795278764, 7572054526953⟩,
   ⟨3, 7, 6, 14409558687160, 6154639276240, -9490349526840, -561559143600⟩,
   ⟨4, 5, 4, 172639926480, 17629017000, -14518014000, 25209494310⟩,
   ⟨4, 6, 5, 15209348000, 1123417750, 1728335000, 1382668000⟩,
   ⟨4, 7, 6, 92030382080, 53898499515, -93993638462, 29730747329⟩,
   ⟨5, 6, 5, 448968300, 108609600, -67320000, 111615625⟩]

/-- For each other pair `i < j`: multipliers `l ≥ 0` on half-spaces of the two bodies with `∑ l (a, b, c) = 0`
and `∑ l h < 0`. -/
def apart8 : List (ℕ × ℕ × List (ℤ × HS)) :=
  [(0, 4, [(227, ⟨4, 5, 18, -1⟩), (46, ⟨15, 11, -19, 9⟩), (63, ⟨-14, -9, 3, -1⟩), (179, ⟨-4, -6, -19, -2⟩)]),
   (0, 5, [(348, ⟨4, 5, 18, -1⟩), (648, ⟨-14, -9, 3, -1⟩), (512, ⟨15, 14, 8, 3⟩), (769, ⟨0, -4, -16, -2⟩)]),
   (1, 3, [(2884, ⟨-4, -5, -18, 1⟩), (5409, ⟨-7, -13, 16, -3⟩), (3333, ⟨14, 9, -3, 1⟩), (2737, ⟨1, 20, -9, -6⟩)]),
   (1, 5, [(372, ⟨-4, -5, -18, 1⟩), (554, ⟨-7, -13, 16, -3⟩), (2221, ⟨-2, -18, 20, 4⟩), (2452, ⟨4, 20, -19, -4⟩)]),
   (2, 4, [(1277, ⟨-15, -11, 19, -9⟩), (703, ⟨7, 13, -16, 3⟩), (737, ⟨1, 0, -11, 1⟩), (1227, ⟨11, 4, -4, 3⟩)]),
   (2, 6, [(223, ⟨-15, -11, 19, -9⟩), (227, ⟨7, 13, -16, 3⟩), (380, ⟨-16, 9, 7, -17⟩), (653, ⟨12, -6, -5, 7⟩)]),
   (5, 7, [(1966, ⟨-2, -2, -20, -1⟩), (921, ⟨5, -17, 7, 12⟩), (857, ⟨-9, 13, 17, -13⟩), (1408, ⟨5, 6, 13, 1⟩)]),
   (6, 7, [(302, ⟨-15, -14, -8, -3⟩), (363, ⟨10, 13, 7, 3⟩), (239, ⟨2, -10, -12, -1⟩), (211, ⟨2, 9, 13, -1⟩)])]

/-- Table 3: for each body `d` a group `S` of other bodies and a direction `v`. -/
def moves8 : List (List ℕ × ℤ × ℤ × ℤ) :=
  [([1], -1, 2, -2),
   ([2], 1, 1, -1),
   ([1, 3, 4, 5, 6], -1, 1, 1),
   ([0], -1, -1, -1),
   ([1], 1, 1, 0),
   ([4], -1, -1, 1),
   ([3, 4, 5], -2, -1, 2),
   ([3], 1, -2, 2)]

/-- The half-spaces `(a, b, c, h)`, for `a x + b y + c z ≤ h`, of the 9 bodies. -/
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

/-- A mark `(x, y, z) / w` on the common plane of each pair `i < j` that touches: rows `(i, j, k, w, x, y, z)`. -/
def touch9 : List Row :=
  [⟨0, 1, 0, 4281886177296, 1768391843064, -4191773913768, 1384310806956⟩,
   ⟨0, 2, 1, 640667303273256, -390590752020121, 109610692963800, 164299166180143⟩,
   ⟨0, 3, 2, 735765169438152, -379454091064437, 212192199822887, 297033515517314⟩,
   ⟨0, 7, 6, 168483977540928, -89394472739208, 64556114859516, 55837791443077⟩,
   ⟨0, 8, 7, 4384427718552, -429032033004, -428810081616, 504939407700⟩,
   ⟨1, 2, 1, 4281886177296, 1384310806956, 1768391843064, -4191773913768⟩,
   ⟨1, 4, 3, 735765169438152, 297033515517314, -379454091064437, 212192199822887⟩,
   ⟨1, 6, 5, 4384427718552, 504939407700, -429032033004, -428810081616⟩,
   ⟨1, 8, 7, 168483977540928, 55837791443077, -89394472739208, 64556114859516⟩,
   ⟨2, 5, 4, 735765169438152, 212192199822887, 297033515517314, -379454091064437⟩,
   ⟨2, 6, 5, 168483977540928, 64556114859516, 55837791443077, -89394472739208⟩,
   ⟨2, 7, 6, 4384427718552, -428810081616, 504939407700, -429032033004⟩,
   ⟨3, 4, 3, 35606813914922679, -12417594423537069, 28083647157251400, 16094573188245747⟩,
   ⟨3, 5, 4, 1854071384150700, 479231614590300, 527769329373000, 30047791573800⟩,
   ⟨3, 7, 6, 34708973638292811, -11648724230302471, 27508213651885997, 10485165910260736⟩,
   ⟨3, 8, 7, 2947176314492553, -160433744295825, 493664835002625, 899900696623500⟩,
   ⟨4, 5, 4, 58701530628473098, 18674760475867737, -3537844876777800, 23845361975687335⟩,
   ⟨4, 6, 5, 4858726228807286, 1483579756157000, -264491689066150, 813857749287750⟩,
   ⟨4, 8, 7, 57221347688657282, 8499912719069470, -7058576236757856, 23257576886044200⟩,
   ⟨5, 6, 5, 57221347688657282, 23257576886044200, 8499912719069470, -7058576236757856⟩,
   ⟨5, 7, 6, 4858726228807286, 813857749287750, 1483579756157000, -264491689066150⟩,
   ⟨6, 7, 6, 2594881297733760, -118471613728608, 143315884887552, -248030884334016⟩,
   ⟨6, 8, 7, 119441783705328, 4388864180400, -8066270377872, -4804651313280⟩,
   ⟨7, 8, 7, 2594881297733760, -248030884334016, -118471613728608, 143315884887552⟩]

/-- For each other pair `i < j`: multipliers `l ≥ 0` on half-spaces of the two bodies with `∑ l (a, b, c) = 0`
and `∑ l h < 0`. -/
def apart9 : List (ℕ × ℕ × List (ℤ × HS)) :=
  [(0, 4, [(1, ⟨23, 13, -2, 0⟩), (1, ⟨-23, -13, 2, -1⟩)]),
   (0, 5, [(716, ⟨19, 13, 12, -1⟩), (608, ⟨-13, -12, -19, 1⟩), (121, ⟨12, 8, 22, 5⟩), (298, ⟨-24, -10, 1, -6⟩)]),
   (0, 6, [(373, ⟨19, 13, 12, -1⟩), (227, ⟨-13, -12, -19, 1⟩), (203, ⟨-4, 10, -24, -2⟩), (277, ⟨-12, -15, 17, 0⟩)]),
   (1, 3, [(235, ⟨-19, -13, -12, 1⟩), (392, ⟨12, 19, 13, -1⟩), (16, ⟨-2, 23, 13, 0⟩), (207, ⟨-1, -23, -12, -7⟩)]),
   (1, 5, [(1, ⟨-2, 23, 13, 0⟩), (1, ⟨2, -23, -13, -1⟩)]),
   (1, 7, [(227, ⟨-19, -13, -12, 1⟩), (373, ⟨12, 19, 13, -1⟩), (203, ⟨-24, -4, 10, -2⟩), (277, ⟨17, -12, -15, 0⟩)]),
   (2, 3, [(1, ⟨13, -2, 23, 0⟩), (1, ⟨-13, 2, -23, -1⟩)]),
   (2, 4, [(1334, ⟨13, 12, 19, -1⟩), (1076, ⟨-12, -19, -13, 1⟩), (363, ⟨10, 10, 22, 4⟩), (806, ⟨-10, 1, -24, -6⟩)]),
   (2, 8, [(373, ⟨13, 12, 19, -1⟩), (227, ⟨-12, -19, -13, 1⟩), (203, ⟨10, -24, -4, -2⟩), (277, ⟨-15, 17, -12, 0⟩)]),
   (3, 6, [(34, ⟨-12, -8, -22, -5⟩), (377, ⟨-1, -23, -12, -7⟩), (81, ⟨15, -17, 12, 0⟩), (430, ⟨-1, 24, 10, 6⟩)]),
   (4, 7, [(34, ⟨-22, -10, -10, -4⟩), (673, ⟨-12, -1, -23, -7⟩), (117, ⟨12, 15, -17, 0⟩), (742, ⟨10, -1, 24, 6⟩)]),
   (5, 8, [(4, ⟨-23, -13, 2, 0⟩), (97, ⟨-23, -12, -1, -7⟩), (13, ⟨-17, 12, 15, 0⟩), (106, ⟨24, 10, -1, 6⟩)])]

/-! ## The eight bodies: which pairs touch, and the removal of a body -/

theorem touch8_check : touch8.all (fun r => r.check planes8 8 (2 ^ r.i)) = true := by decide +kernel

theorem pairs8_check : (List.range 8).all (fun i => (List.range 8).all fun j =>
    pairOK planes8 touch8 apart8 i j) = true := by decide +kernel

theorem moves8_check : (List.range 8).all (fun d => moveCheck planes8 8 d
    (moves8.getD d ([], 0, 0, 0)).1 (moves8.getD d ([], 0, 0, 0)).2) = true := by decide +kernel

/-- **The list `touch8` holds 20 different pairs `i < j` of the eight bodies.** -/
theorem eight_touch_count : touch8.length = 20 ∧ (touch8.map fun r => (r.i, r.j)).Nodup ∧
    ∀ r ∈ touch8, r.i < r.j ∧ r.j < 8 := by decide +kernel

/-- **The two bodies of each of the 20 pairs of `touch8` share a disc.** -/
theorem eight_touch {r : Row} (hr : r ∈ touch8) : ∃ N p : V, ∃ ρ > 0, N ≠ 0 ∧ disc N p ρ ⊆
    bodies planes8 8 (Fin.ofNat 8 r.i) ∩ bodies planes8 8 (Fin.ofNat 8 r.j) :=
  touch_of_check (n := 7) (List.all_eq_true.1 touch8_check r hr)

/-- **The two bodies of every other pair have no common point.** -/
theorem eight_apart {i j : Fin 8} (hij : i < j) (hT : ∀ r ∈ touch8, ¬ (r.i = i.val ∧ r.j = j.val)) :
    bodies planes8 8 i ∩ bodies planes8 8 j = ∅ :=
  apart_of_pairOK (List.all_eq_true.1 (List.all_eq_true.1 pairs8_check i (List.mem_range.2 i.2)) j
    (List.mem_range.2 j.2)) hij hT

/-- **If any one of the eight bodies is removed, some group of the other seven can be translated to
infinity.** For every body `d` there are a group `G` of other bodies, with a body other than `d` left
outside, and a vector `u ≠ 0` such that for every `t ≥ 0` the translates by `t u` of the bodies of `G`
have interiors disjoint from the interiors of the remaining bodies outside `G`. -/
theorem eight_minus_one (d : Fin 8) :
    ∃ (G : Set (Fin 8)) (u : V), (∀ a ∈ G, a.val ≠ d.val) ∧ G.Nonempty ∧ (∃ b, b ∉ G ∧ b.val ≠ d.val) ∧
      u ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → ∀ a ∈ G, ∀ b ∉ G, b.val ≠ d.val →
        Disjoint (interior ((fun x => x + t • u) '' bodies planes8 8 a)) (interior (bodies planes8 8 b)) :=
  moves_of_check (List.all_eq_true.1 moves8_check d (List.mem_range.2 d.2))

/-! ## The nine bodies: which pairs touch -/

theorem touch9_check : touch9.all (fun r => r.check planes9 9 (2 ^ r.i)) = true := by decide +kernel

theorem pairs9_check : (List.range 9).all (fun i => (List.range 9).all fun j =>
    pairOK planes9 touch9 apart9 i j) = true := by decide +kernel

/-- **The list `touch9` holds 24 different pairs `i < j` of the nine bodies.** -/
theorem nine_touch_count : touch9.length = 24 ∧ (touch9.map fun r => (r.i, r.j)).Nodup ∧
    ∀ r ∈ touch9, r.i < r.j ∧ r.j < 9 := by decide +kernel

/-- **The two bodies of each of the 24 pairs of `touch9` share a disc.** -/
theorem nine_touch {r : Row} (hr : r ∈ touch9) : ∃ N p : V, ∃ ρ > 0, N ≠ 0 ∧ disc N p ρ ⊆
    bodies planes9 9 (Fin.ofNat 9 r.i) ∩ bodies planes9 9 (Fin.ofNat 9 r.j) :=
  touch_of_check (n := 8) (List.all_eq_true.1 touch9_check r hr)

/-- **The two bodies of every other pair have no common point.** -/
theorem nine_apart {i j : Fin 9} (hij : i < j) (hT : ∀ r ∈ touch9, ¬ (r.i = i.val ∧ r.j = j.val)) :
    bodies planes9 9 i ∩ bodies planes9 9 j = ∅ :=
  apart_of_pairOK (List.all_eq_true.1 (List.all_eq_true.1 pairs9_check i (List.mem_range.2 i.2)) j
    (List.mem_range.2 j.2)) hij hT

end GF96

#print axioms GF96.eight_touch_count
#print axioms GF96.eight_touch
#print axioms GF96.eight_apart
#print axioms GF96.eight_minus_one
#print axioms GF96.nine_touch_count
#print axioms GF96.nine_touch
#print axioms GF96.nine_apart
