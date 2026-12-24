import Mathlib

/-!
# Eight convex bodies that two hands cannot take apart

Eight explicit polytopes, cut out by one integer plane for each pair, such that each of the 127 splits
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

/-! ## The eight bodies -/

/-- The half-spaces `(a, b, c, h)`, for `a x + b y + c z ≤ h`, of the eight bodies. -/
def planes8 : List (List HS) :=
  [[⟨4, 5, 18, -1⟩, ⟨15, 11, -19, 9⟩, ⟨-14, -9, 3, -1⟩, ⟨-1, 0, 11, -1⟩, ⟨2, 2, 20, 1⟩, ⟨15, 14, 8, 3⟩, ⟨18, 9, 16, 1⟩],
   [⟨-4, -5, -18, 1⟩, ⟨-7, -13, 16, -3⟩, ⟨-1, -20, 9, 6⟩, ⟨4, 6, 19, 2⟩, ⟨-2, -18, 20, 4⟩, ⟨-10, -13, -7, -3⟩, ⟨9, -13, -17, 13⟩],
   [⟨-15, -11, 19, -9⟩, ⟨7, 13, -16, 3⟩, ⟨2, -19, 12, 10⟩, ⟨-11, -4, 4, -3⟩, ⟨-4, -20, 19, 4⟩, ⟨-12, 6, 5, -7⟩, ⟨-16, 9, 7, -17⟩],
   [⟨14, 9, -3, 1⟩, ⟨1, 20, -9, -6⟩, ⟨-2, 19, -12, -10⟩, ⟨-20, -8, 2, -3⟩, ⟨-5, 17, -7, -12⟩, ⟨16, 17, -4, -2⟩, ⟨19, -17, 8, 19⟩],
   [⟨1, 0, -11, 1⟩, ⟨-4, -6, -19, -2⟩, ⟨11, 4, -4, 3⟩, ⟨20, 8, -2, 3⟩, ⟨0, 4, 16, 2⟩, ⟨16, 8, -1, 2⟩, ⟨-5, -6, -13, -1⟩],
   [⟨-2, -2, -20, -1⟩, ⟨2, 18, -20, -4⟩, ⟨4, 20, -19, -4⟩, ⟨5, -17, 7, 12⟩, ⟨0, -4, -16, -2⟩, ⟨-2, 10, 12, 1⟩, ⟨-2, -9, -13, 1⟩],
   [⟨-15, -14, -8, -3⟩, ⟨10, 13, 7, 3⟩, ⟨12, -6, -5, 7⟩, ⟨-16, -17, 4, 2⟩, ⟨-16, -8, 1, -2⟩, ⟨2, -10, -12, -1⟩, ⟨13, -19, -7, 12⟩],
   [⟨-18, -9, -16, -1⟩, ⟨-9, 13, 17, -13⟩, ⟨16, -9, -7, 17⟩, ⟨-19, 17, -8, -19⟩, ⟨5, 6, 13, 1⟩, ⟨2, 9, 13, -1⟩, ⟨-13, 19, 7, -12⟩]]

/-- An interior point of each body: `(w, x, y, z)` for `(x, y, z) / w`. -/
def inner8 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(3, 2, -3, -1), (2, 1, 3, -1), (6, 10, 2, 5), (9, 4, -5, 1), (7, 1, -1, 1), (3, 1, -1, 1), (6, 1, 0, 1), (4, 2, -4, 1)]

def cert8_1 : List Row :=
  [⟨0, 1, 0, 1261288818198, -370967299470, 741934598940, -193727367501⟩,
   ⟨0, 2, 1, 35498786686002, 20861534369029, -20699975310426, -12329778581751⟩,
   ⟨0, 3, 2, 74222593451550, 34733700862092, -49929836549380, -12439770108894⟩,
   ⟨0, 6, 5, 3140856468846, 24731153298, 915052672026, -469891912662⟩,
   ⟨0, 7, 6, 25248694762566, 14135623459039, -20145890523912, -2992469549058⟩]
def cert8_2 : List Row :=
  [⟨1, 0, 0, 6527081689482250, -1022122553915924, 2782327758938000, -908346126028253⟩,
   ⟨1, 2, 1, 6006526981000, 5549508623750, -1762785092250, -130576673500⟩,
   ⟨1, 4, 3, 6493570609808750, -614036807133750, 2840892667603655, -84319345129970⟩,
   ⟨1, 6, 5, 218389486428750, -7638735399750, 72655874443250, -30424364925500⟩,
   ⟨1, 7, 6, 262220541316500, 206768162487250, -83830513705000, -26950405680250⟩]
def cert8_3 : List Row :=
  [⟨0, 2, 1, 485558044792455050, 297291315150301615, -270642734674111800, -151985408278568475⟩,
   ⟨0, 3, 2, 1044748768707575490, 468760848847508589, -659414155926351564, -138941429393206440⟩,
   ⟨0, 6, 5, 86046843496057210, 1805560631135378, 23214366201346320, -11743000724713440⟩,
   ⟨0, 7, 6, 336953077734393120, 188890994721775884, -269504000554823928, -39846801391509840⟩,
   ⟨1, 2, 1, 4273031402498040, 3928263587626560, -1243253635445640, -92721647181345⟩,
   ⟨1, 4, 3, 4252136383414920, -292530267163680, 1410413788110600, 63784795095840⟩,
   ⟨1, 6, 5, 5296887337570920, 386557853037720, 1015015734691560, -167160152664960⟩,
   ⟨1, 7, 6, 5902842890981400, 4722274312785120, -1786524131606760, -647745591576720⟩]
def cert8_4 : List Row :=
  [⟨2, 0, 0, 3262254682112, 1631127341056, -2446691011584, -1674051744768⟩,
   ⟨2, 1, 1, 161266565982976, 151212501613712, -46487129220096, -1852804157137⟩,
   ⟨2, 3, 2, 23059029759104, 10602327716864, -21322153846528, -16311273410560⟩,
   ⟨2, 5, 4, 101387066472320, 103657598119499, -23188866717327, 18757964422144⟩,
   ⟨2, 7, 6, 45031370954880, 37345449381512, -15495709740032, -4077818352640⟩]
def cert8_5 : List Row :=
  [⟨0, 1, 0, 3080556479385000, -896161884912000, 1792323769824000, -469862654936500⟩,
   ⟨0, 3, 2, 20958833001282344, 9370481774675596, -12938337213417000, -2072374358859000⟩,
   ⟨0, 6, 5, 7505355786138000, 59744125660800, 2184394594473000, -1120202356140000⟩,
   ⟨0, 7, 6, 1120202356140000, 575659544127500, -728131531491000, -168030353421000⟩,
   ⟨2, 1, 1, 168039894708163520, 154359491383686055, -52371018642661621, -6526655424580578⟩,
   ⟨2, 3, 2, 55167009374452640, 24364401246045000, -48756725361755600, -35286374218410000⟩,
   ⟨2, 5, 4, 77237952455853000, 90008259315849000, -7323322903265250, 27500967843237000⟩,
   ⟨2, 7, 6, 51831500936550944, 43252834887808378, -17307126402363000, -4760860013595000⟩]
def cert8_6 : List Row :=
  [⟨1, 0, 0, 20892409921671600, -3285607745388356, 8914166561962480, -2906711763885032⟩,
   ⟨2, 0, 0, 4345591694080, 2172795847040, -3071163360720, -2121114974160⟩,
   ⟨1, 4, 3, 20779541565741920, -1977494928019520, 9114995066657410, -274784608230660⟩,
   ⟨1, 6, 5, 692641353047280, -25843735219120, 231884886965760, -96877445603120⟩,
   ⟨1, 7, 6, 838907177126720, 661219382336240, -268281075890075, -86303816179425⟩,
   ⟨2, 3, 2, 13809788989360, 6309464863520, -12291251001120, -9004567404560⟩,
   ⟨2, 5, 4, 3175624699520, 3802392732320, -423068422140, 1023721120240⟩,
   ⟨2, 7, 6, 7625677732400, 6172359356345, -2862240683120, -731229371600⟩]
def cert8_7 : List Row :=
  [⟨0, 3, 2, 77291643356928000, 35310319212168000, -49380772144704000, -9124707896304000⟩,
   ⟨0, 6, 5, 315787278529522800, -6047191633122640, 112180232372208000, -66556692890688000⟩,
   ⟨0, 7, 6, 658589211103824000, 399602052411884938, -382509110892553876, -193229108392320000⟩,
   ⟨1, 4, 3, 78365138403552000, -19859658362544000, 56895237471072000, -5536974451008000⟩,
   ⟨1, 6, 5, 324732251603760000, 5904222756432000, 71552573684592000, -2146990093248000⟩,
   ⟨1, 7, 6, 1457739557866191600, 1149747381851270914, -465384183845876023, -150170201506039075⟩,
   ⟨2, 3, 2, 61189217657568000, 27910871212224000, -54352749202752000, -39719316725088000⟩,
   ⟨2, 5, 4, 13955435606112000, 17175920745984000, -1637079946101600, 4830727709808000⟩,
   ⟨2, 7, 6, 1610105170129856400, 1344842665965223425, -535674028265376000, -147605568910800000⟩]
def cert8_8 : List Row :=
  [⟨3, 0, 0, 4604784977520, 2085791104800, -2920107546720, -561559143600⟩,
   ⟨3, 2, 2, 6682553808840, 3032419375440, -6216910511244, -4780050031343⟩,
   ⟨3, 4, 3, 28141392564740, 10931172027067, -15371009996890, 5615591436000⟩,
   ⟨3, 5, 4, 2190080660040, 898494629760, -1027322903880, 617715057960⟩,
   ⟨3, 6, 5, 15555922341960, 6345618322680, -6020795278764, 7572054526953⟩,
   ⟨3, 7, 6, 14409558687160, 6154639276240, -9490349526840, -561559143600⟩]
def cert8_9 : List Row :=
  [⟨0, 1, 0, 4641280483435200, -1392384145030560, 2700381372180480, -698536153567520⟩,
   ⟨0, 2, 1, 31231232852468688, 20497606993631740, -19788732243010080, -10068055023202788⟩,
   ⟨0, 6, 5, 11392233913886400, 67509534304512, 3333283256285280, -1687738357612800⟩,
   ⟨0, 7, 6, 9282560966870400, 5194483611763840, -7257274937735040, -1181416850328960⟩,
   ⟨3, 2, 2, 7046307643033440, 3206702879464320, -6275721840281280, -4599087024494880⟩,
   ⟨3, 4, 3, 126542452542707736, 47623909572435548, -65572689599107709, 24134658513863040⟩,
   ⟨3, 5, 4, 4641280483435200, 1814318734433760, -2012876188270560, 1772125275493440⟩,
   ⟨3, 6, 5, 55864139636983680, 23628337006579200, -21695378425002936, 30240059538546162⟩,
   ⟨3, 7, 6, 44700979659627600, 18891907038343440, -29619808176104640, -1645544898672480⟩]
def cert8_10 : List Row :=
  [⟨1, 0, 0, 4352939942171184, -1339366136052672, 2567118427434288, -657281529729552⟩,
   ⟨3, 0, 0, 8371038350329200, 3826760388721920, -5357464544210688, -1004524602039504⟩,
   ⟨1, 2, 1, 11216444094450504, 9851428468443032, -3460029184802736, -604357025417866⟩,
   ⟨1, 4, 3, 9933632175723984, -1562593825394784, 3571643029473792, 246725340851808⟩,
   ⟨1, 6, 5, 8817493729013424, 334841534013168, 2318133697014240, -1004524602039504⟩,
   ⟨1, 7, 6, 5897838889752264, 4687781476184352, -1785821514736896, -662717211149448⟩,
   ⟨3, 2, 2, 6696830680263360, 3013573806118512, -6015986193474936, -4446881540468934⟩,
   ⟨3, 4, 3, 10682114831600940, 4063771934378317, -5623471011907924, 2120663048750064⟩,
   ⟨3, 5, 4, 7143286058947584, 2790346116776400, -2842870278974544, 3348415340131680⟩,
   ⟨3, 6, 5, 8705879884342368, 3683256874144848, -3414070542879360, 4576167631513296⟩,
   ⟨3, 7, 6, 5134236854868576, 2279272196440512, -3348415340131680, -334841534013168⟩]
def cert8_11 : List Row :=
  [⟨0, 2, 1, 61566698401158600, 30783349200579300, -44464837734170100, -30603329614611000⟩,
   ⟨0, 6, 5, 314674236272588400, 2280248088931800, 92350047601737900, -47885209867567800⟩,
   ⟨0, 7, 6, 44464837734170100, 23942604933783900, -30783349200579300, -6840744266795400⟩,
   ⟨1, 2, 1, 333351975199990500, 290324952088977532, -102611164001931000, -18857899562639486⟩,
   ⟨1, 4, 3, 215483444404055100, -27362977067181600, 75248186934749400, 4680509235175800⟩,
   ⟨1, 6, 5, 682956985731246720, -6840744266795400, 212594517928758420, -92350047601737900⟩,
   ⟨1, 7, 6, 171018606669885000, 135625899723807548, -51305582000965500, -19743307245981504⟩,
   ⟨3, 2, 2, 194961211603668900, 88929675468340200, -175790671360989360, -130689165896565770⟩,
   ⟨3, 4, 3, 222324188670850500, 84312173088253305, -116292652535521800, 44464837734170100⟩,
   ⟨3, 5, 4, 307178069911120980, 123133396802317200, -121463555747231880, 143655629602703400⟩,
   ⟨3, 6, 5, 239426049337839000, 99190791868533300, -91746452519373600, 126553768935714900⟩,
   ⟨3, 7, 6, 150496373869498800, 69127521011827200, -95770419735135600, -10261116400193100⟩]
def cert8_12 : List Row :=
  [⟨2, 0, 0, 2378690657280, 1040677162560, -1709683909920, -1294977972960⟩,
   ⟨3, 0, 0, 6169728892320, 2814076000800, -3939706401120, -743340830400⟩,
   ⟨2, 1, 1, 14903254884000, 14458381613671, -4579026132821, -189277067686⟩,
   ⟨2, 5, 4, 7433408304000, 8697087715680, -754490942856, 2601692906400⟩,
   ⟨2, 7, 6, 3270699653760, 2346169495950, -1486681660800, -669006747360⟩,
   ⟨3, 4, 3, 14353036916400, 5579683839282, -7842063444915, 2899029238560⟩,
   ⟨3, 5, 4, 2973363321600, 1189345328640, -1412347577760, 817674913440⟩,
   ⟨3, 6, 5, 5277719895840, 2155688408160, -2002647648960, 2750361072480⟩,
   ⟨3, 7, 6, 7606854497760, 3373724084640, -4906049480640, -371670415200⟩]
def cert8_13 : List Row :=
  [⟨0, 1, 0, 215037883080, -66900674736, 124244110224, -31591985292⟩,
   ⟨0, 6, 5, 535205397888, 3185746416, 157694447592, -81236533608⟩,
   ⟨0, 7, 6, 100351012104, 54157689072, -71679294360, -14335858872⟩,
   ⟨2, 1, 1, 1483412626896, 1349306584351, -457985316557, -59931306592⟩,
   ⟨2, 5, 4, 76457913984, 90793772856, -10751894154, 23893098120⟩,
   ⟨2, 7, 6, 181587545712, 146942553438, -66900674736, -19114478496⟩,
   ⟨3, 4, 3, 2383776399516, 890297922603, -1184886103251, 587770213752⟩,
   ⟨3, 5, 4, 463526103528, 181587545712, -185241784248, 215037883080⟩,
   ⟨3, 6, 5, 353617852176, 148137208344, -138298873824, 181587545712⟩,
   ⟨3, 7, 6, 1393056113352, 641555300904, -898380489312, -124244110224⟩]
def cert8_14 : List Row :=
  [⟨1, 0, 0, 57118406089259211840, -17524965504659076360, 33102712619911588680, -8474005953898936100⟩,
   ⟨2, 0, 0, 27261057451691896560, 13630528725845948280, -19472183894065640400, -13425558369066309960⟩,
   ⟨3, 0, 0, 100606283452672475400, 47382314142226391640, -76590589983324852240, -42189731770475554200⟩,
   ⟨1, 4, 3, 105764748736444684470, -25962911858754187200, 74492705390154781252, -6925004601738029988⟩,
   ⟨1, 6, 5, 68801716425698596080, 5192582371750837440, 12931527252725643240, -1947218389406564040⟩,
   ⟨1, 7, 6, 76590589983324852240, 61616445095971344316, -23366620672878768480, -8080211480709234708⟩,
   ⟨2, 5, 4, 20121256690534495080, 24015693469347623160, -2661198465522304188, 6490727964688546800⟩,
   ⟨2, 7, 6, 53873042106914938440, 43650145562530477230, -20121256690534495080, -5192582371750837440⟩,
   ⟨3, 4, 3, 128556483015603393700, 49984615725317335419, -68801716425698596080, 31804567026973879320⟩,
   ⟨3, 5, 4, 83743860765501676590, 33102712619911588680, -40022937114799575240, 22717547876409913800⟩,
   ⟨3, 6, 5, 92817409895046219240, 38295294991662426120, -35660823053053545360, 48031386938695246320⟩,
   ⟨3, 7, 6, 65882551765678838810, 29192857902123579530, -42838804566944408880, -3894436778813128080⟩]
def cert8_15 : List Row :=
  [⟨0, 6, 5, 1075831049740126680, 5517082306359624, 319202619153663960, -165512469190788720⟩,
   ⟨0, 7, 6, 224624065330356120, 125447942918415260, -141867830734961760, -47289276911653920⟩,
   ⟨1, 4, 3, 638405238307327920, -130045511507048280, 378314215293231360, -24889093111396800⟩,
   ⟨1, 6, 5, 2354528622105357984, 47289276911653920, 519708120491563344, -23644638455826960⟩,
   ⟨1, 7, 6, 585810835496081910, 480431893445605188, -177334788418702200, -58017739470322914⟩,
   ⟨2, 5, 4, 236446384558269600, 319202619153663960, -32511377876762070, 82756234595394360⟩,
   ⟨2, 7, 6, 449248130660712240, 363536316258339510, -165512469190788720, -47289276911653920⟩,
   ⟨3, 4, 3, 591115961395674000, 230535224944312860, -319202619153663960, 141867830734961760⟩,
   ⟨3, 5, 4, 1147628330060687046, 484715088344452680, -545826979654183656, 295557980697837000⟩,
   ⟨3, 6, 5, 709339153674808800, 295557980697837000, -277676639971004368, 356775779751983836⟩,
   ⟨3, 7, 6, 520182046028193120, 231040600337059243, -339848419388321599, -35466957683740440⟩]
def cert8_16 : List Row :=
  [⟨4, 1, 1, 78812076000, -23159689000, 53578385000, -3747758000⟩,
   ⟨4, 3, 3, 26602532320, 10610514100, -15167667630, 5530672000⟩,
   ⟨4, 5, 4, 172639926480, 17629017000, -14518014000, 25209494310⟩,
   ⟨4, 6, 5, 15209348000, 1123417750, 1728335000, 1382668000⟩,
   ⟨4, 7, 6, 92030382080, 53898499515, -93993638462, 29730747329⟩]
def cert8_17 : List Row :=
  [⟨0, 1, 0, 3584895874560, -1062191370240, 2091189260160, -544004260800⟩,
   ⟨0, 2, 1, 42140855585920, 27320979808536, -27302902557535, -14199206909375⟩,
   ⟨0, 3, 2, 99481531094400, 44450493886365, -61256154381030, -9493335371520⟩,
   ⟨0, 6, 5, 8796272284800, 33193480320, 2589091464960, -1294545732480⟩,
   ⟨0, 7, 6, 27849329988480, 15597247585920, -22140051373440, -3352541512320⟩,
   ⟨4, 1, 1, 12978650805120, -4447926362880, 11783685513600, -1418584527360⟩,
   ⟨4, 3, 3, 4381539402240, 1722741628608, -2423124063360, 962610929280⟩,
   ⟨4, 5, 4, 17502156599200, -564289165440, -1659674016000, 2602688078900⟩,
   ⟨4, 6, 5, 7136598268800, 547692425280, 763450047360, 597482645760⟩,
   ⟨4, 7, 6, 7368952631040, 4348345921920, -7833661355520, 2509937781120⟩]
def cert8_18 : List Row :=
  [⟨1, 0, 0, 168169955282784, -7809201743616, 57721395094272, -23641117987760⟩,
   ⟨1, 2, 1, 4474311319296, 4113031523328, -1306165416192, -100741481568⟩,
   ⟨1, 6, 5, 5558150707200, 416861303040, 1051773133824, -166744521216⟩,
   ⟨1, 7, 6, 6169547284992, 4946754129408, -1861980486912, -675151835904⟩,
   ⟨4, 3, 3, 38572407959904, 15391776191500, -22041643992730, 7892574004224⟩,
   ⟨4, 5, 4, 277919983301688, 43409157023232, -25428539485440, 41097132784071⟩,
   ⟨4, 6, 5, 25706447020800, 2876342990976, 1028257880832, 2834656860672⟩,
   ⟨4, 7, 6, 95739145931520, 53274914973028, -117876084390608, 41278544416156⟩]
def cert8_19 : List Row :=
  [⟨0, 2, 1, 42922188378160, 17733933726967, -30883067499559, -24210759578636⟩,
   ⟨0, 3, 2, 46746602448000, 22735301399454, -38630382555604, -25375275285360⟩,
   ⟨0, 6, 5, 6371765159760, -22357070736, 1900351012560, -894282829440⟩,
   ⟨0, 7, 6, 894282829440, 484403199280, -670712122080, -111785353680⟩,
   ⟨1, 2, 1, 2571063134640, 2347492427280, -782497475760, -90825599865⟩,
   ⟨1, 6, 5, 26493128822160, -670712122080, 8555878993200, -3577131317760⟩,
   ⟨1, 7, 6, 3465345964080, 2794633842000, -1006068183120, -401112151440⟩,
   ⟨4, 3, 3, 3241775256720, 1268763764268, -1788565658880, 670712122080⟩,
   ⟨4, 5, 4, 56031561673360, 20680290430800, -27610982358960, 13906690798910⟩,
   ⟨4, 6, 5, 7042477281840, 405221907090, 1006068183120, 447141414720⟩,
   ⟨4, 7, 6, 5365696976640, 3129989903040, -5701053037680, 1840158899040⟩]
def cert8_20 : List Row :=
  [⟨2, 0, 0, 1318470649882400, 810144616192800, -794259427640000, -444785279478400⟩,
   ⟨2, 1, 1, 1985648569100000, 1826796683572000, -571866787900800, -37727322812900⟩,
   ⟨4, 1, 1, 1969763380547200, -142966696975200, 651292730664800, 31770377105600⟩,
   ⟨2, 3, 2, 8175841160144000, 3653593367144000, -7239325989414400, -5257997410976800⟩,
   ⟨2, 5, 4, 1064307633037600, 1254929895671200, -131847064988240, 349474148161600⟩,
   ⟨2, 7, 6, 14055176379126400, 11692053613766050, -4749671377287200, -1302585461329600⟩,
   ⟨4, 3, 3, 11428866231913200, 4565365043032530, -6539835794160275, 2351007905814400⟩,
   ⟨4, 5, 4, 1842681872124800, 301818582503200, -238277828292000, 289904691088600⟩,
   ⟨4, 6, 5, 4082493458069600, 308768352495050, 444785279478400, 333588959608800⟩,
   ⟨4, 7, 6, 13470455280553600, 7243645980076800, -15895132531174006, 5586386197477972⟩]
def cert8_21 : List Row :=
  [⟨0, 1, 0, 3135476495239200, -922198969188000, 1844397938376000, -481592795020400⟩,
   ⟨0, 3, 2, 5902073402803200, 2694138417127800, -3781015773670800, -737759175350400⟩,
   ⟨0, 6, 5, 7654251444260400, 55331938151280, 2213277526051200, -1106638763025600⟩,
   ⟨0, 7, 6, 14662963610089200, 8181954187740200, -11619707011768800, -1752178041457200⟩,
   ⟨2, 1, 1, 18167319693003600, 17668909693623680, -5533193815128000, -171944426269315⟩,
   ⟨4, 1, 1, 5994293299722000, -829979072269200, 2121057629132400, 135903005985600⟩,
   ⟨2, 3, 2, 25338056782449600, 11250827424093600, -22402491329937600, -16230701857708800⟩,
   ⟨2, 5, 4, 1106638763025600, 1291078556863200, -129107855686320, 368879587675200⟩,
   ⟨2, 7, 6, 27357910598743200, 22791063277128825, -9221989691880000, -2489937216807600⟩,
   ⟨4, 3, 3, 3781015773670800, 1498573324930500, -2121057629132400, 829979072269200⟩,
   ⟨4, 5, 4, 2397717319888800, 368879587675200, -368879587675200, 391934561904900⟩,
   ⟨4, 6, 5, 6178733093559600, 484154458823700, 645539278431600, 553319381512800⟩,
   ⟨4, 7, 6, 38971418708527200, 20702169546461025, -46115174713778191, 16319355327607017⟩]
def cert8_22 : List Row :=
  [⟨1, 0, 0, 487951043112000, -146385312933600, 281927269353600, -72891452119200⟩,
   ⟨2, 0, 0, 233132165042400, 113855243392800, -162650347704000, -114711297854400⟩,
   ⟨1, 6, 5, 607227964761600, 43373426054400, 115523452087200, -16265034770400⟩,
   ⟨1, 7, 6, 650601390816000, 520481112652800, -195180417244800, -72714273091200⟩,
   ⟨2, 3, 2, 742769921181600, 336144051921600, -660303341380800, -482529364855200⟩,
   ⟨2, 5, 4, 319879017151200, 379517477976000, -36867412146240, 108433565136000⟩,
   ⟨2, 7, 6, 2710594672697600, 2255497275536050, -916263625399200, -249397199812800⟩,
   ⟨4, 3, 3, 2110499576109600, 836345629044330, -1190993166433725, 433734260544000⟩,
   ⟨4, 5, 4, 878311877601600, 151806991190400, -97590208622400, 134186536855800⟩,
   ⟨4, 6, 5, 970480407967200, 74886930922050, 103011886879200, 81325173852000⟩,
   ⟨4, 7, 6, 1781706656381600, 997284637187650, -2133916748728146, 738367997139402⟩]
def cert8_23 : List Row :=
  [⟨0, 3, 2, 41443308594979200, 18843042781508400, -26300561223736800, -4781920222497600⟩,
   ⟨0, 6, 5, 53132446916640000, 247951418944320, 15674071840408800, -7969867037496000⟩,
   ⟨0, 7, 6, 14080098432909600, 8132216180852400, -9032515975828800, -3187946814998400⟩,
   ⟨1, 6, 5, 99357675734116800, -1328311172916000, 27955841300755200, -7438542568329600⟩,
   ⟨1, 7, 6, 28957183569568800, 23112614408738400, -8766853741245600, -3203574005268000⟩,
   ⟨2, 3, 2, 32942117088316800, 15142747371242400, -29334703587134400, -21518641001239200⟩,
   ⟨2, 5, 4, 7438542568329600, 9032515975828800, -1022799603145320, 2390960111248800⟩,
   ⟨2, 7, 6, 132776359214262400, 108332011252774400, -51804135743724000, -8235529272079200⟩,
   ⟨4, 3, 3, 102210015426682800, 40630937114978160, -58001757869421150, 20987316532072800⟩,
   ⟨4, 5, 4, 13814436198326400, 3984933518748000, -5844569160830400, 3187946814998400⟩,
   ⟨4, 6, 5, 43834268706228000, 3304174042628550, 4781920222497600, 3453609049581600⟩,
   ⟨4, 7, 6, 78903394861127200, 43579949427354515, -92681473413186078, 32084037554113161⟩]
def cert8_24 : List Row :=
  [⟨3, 0, 0, 68013816767680, 32126342021600, -51558861098080, -27424926116000⟩,
   ⟨4, 1, 1, 412470888784640, -160161568517440, 405888906516800, -51039230919040⟩,
   ⟨3, 2, 2, 61431834499840, 28521923160640, -54965325605120, -40588890651680⟩,
   ⟨3, 5, 4, 36200902473120, 14260961580320, -16842131097120, 10969970446400⟩,
   ⟨3, 6, 5, 65819822678400, 27424926116000, -25553578216320, 34006908383840⟩,
   ⟨3, 7, 6, 111700001282240, 48525832288450, -73187593686330, -5484985223200⟩,
   ⟨4, 5, 4, 1094466408418600, 112990695597920, -148094601026400, 173831951308925⟩,
   ⟨4, 6, 5, 81177781303360, 6170608376100, 8775976357120, 6581982267840⟩,
   ⟨4, 7, 6, 694540677262880, 408287757057110, -707517872574952, 222939163648234⟩]
def cert8_25 : List Row :=
  [⟨0, 1, 0, 5687196660000, -1592415064800, 3184830129600, -846760391600⟩,
   ⟨0, 2, 1, 2729854396800, 1364927198400, -2047390797600, -1400846335200⟩,
   ⟨0, 6, 5, 13876759850400, 45497573280, 4094781595200, -2047390797600⟩,
   ⟨0, 7, 6, 2047390797600, 998418969200, -1364927198400, -227487866400⟩,
   ⟨4, 1, 1, 145743893073600, -24568689571200, 52322209272000, 3991015200000⟩,
   ⟨3, 2, 2, 9327002522400, 4322269461600, -8333239737600, -6142172392800⟩,
   ⟨3, 5, 4, 5004733060800, 2047390797600, -2368550138400, 1364927198400⟩,
   ⟨3, 6, 5, 9099514656000, 3867293728800, -3586279305600, 4777245194400⟩,
   ⟨3, 7, 6, 20098752547200, 8761506569290, -13099252076770, -909951465600⟩,
   ⟨4, 5, 4, 226064071727400, 3412317996000, -15696662781600, 32182174661325⟩,
   ⟨4, 6, 5, 11146905453600, 881515482300, 1137439332000, 909951465600⟩,
   ⟨4, 7, 6, 77573362442400, 45503130676290, -79092419581216, 24970171272942⟩]
def cert8_26 : List Row :=
  [⟨1, 0, 0, 22110690362014800, -6573448486004400, 13146896972008800, -3419521182113400⟩,
   ⟨3, 0, 0, 37050346012024800, 17500739475726000, -28086552622018800, -14939655650010000⟩,
   ⟨1, 2, 1, 91430692578061200, 79412245555704221, -27757816612504615, -4953623425425878⟩,
   ⟨1, 6, 5, 111871206052023600, 8366207164005600, 23885768974158000, -8366207164005600⟩,
   ⟨1, 7, 6, 29879311300020000, 24244200503439294, -8963793390006000, -3159054605836962⟩,
   ⟨3, 2, 2, 33464828656022400, 15537241876010400, -29942215113283200, -22110690362014800⟩,
   ⟨3, 5, 4, 85448701228559760, 32269656204021600, -41721253011088560, 22110690362014800⟩,
   ⟨3, 6, 5, 35855173560024000, 14939655650010000, -13920243852715200, 18525173006012400⟩,
   ⟨3, 7, 6, 26293793944017600, 12077532146534400, -16732414328011200, -1792758678001200⟩,
   ⟨4, 5, 4, 119045305308777120, -4183103582002800, -11354138294007600, 17719197737099040⟩,
   ⟨4, 6, 5, 44221380724029600, 3361422521252250, 4780689808003200, 3585517356002400⟩,
   ⟨4, 7, 6, 45416553176030400, 26891380170018000, -48404484306032400, 15491273704779600⟩]
def cert8_27 : List Row :=
  [⟨0, 2, 1, 2073733652248128, 1036866826124064, -1471681946756736, -1015742204878752⟩,
   ⟨0, 6, 5, 10602799480042848, 55745528286240, 3110600478372192, -1572023897671968⟩,
   ⟨0, 7, 6, 1538576580700224, 841757477122224, -1036866826124064, -267578535773952⟩,
   ⟨1, 2, 1, 18701428108274496, 16207251033747973, -5814889190872463, -1140442910620606⟩,
   ⟨1, 6, 5, 33450293958071328, -668946339434880, 10683245463512544, -4548835108157184⟩,
   ⟨1, 7, 6, 5786385836111712, 4615494882109710, -1739260482530688, -651363273974466⟩,
   ⟨3, 2, 2, 6555674126461824, 2976811210485216, -5840957774328768, -4281256572383232⟩,
   ⟨3, 5, 4, 18952545660826752, 8060803390190304, -9051758700532704, 4749519009987648⟩,
   ⟨3, 6, 5, 6990489247094496, 2909916576541728, -2703330207010368, 3645757549920096⟩,
   ⟨3, 7, 6, 5050544862733344, 2274417554078592, -3244389746259168, -301025852745696⟩,
   ⟨4, 5, 4, 17492946776222112, 234131218802208, -2040286335276384, 2696689930846860⟩,
   ⟨4, 6, 5, 8595960461738208, 650132223638274, 936524875208832, 702393656406624⟩,
   ⟨4, 7, 6, 8395276559907744, 4716071693015904, -9766616555749248, 3339585956101824⟩]
def cert8_28 : List Row :=
  [⟨2, 0, 0, 46883359221165308800, 24608010304113734400, -29939745870005043520, -20114067526254591680⟩,
   ⟨3, 0, 0, 31375213137745011360, 14676920431382120160, -23582676541442328800, -12714138657125429440⟩,
   ⟨2, 1, 1, 18045874223016738560, 16610406955276770720, -5331735565891309120, -448583521168739950⟩,
   ⟨4, 1, 1, 23172543036373766560, -2255734277877092320, 7997603348836963680, 388547531117585280⟩,
   ⟨2, 5, 4, 6562136081096995840, 7792536596302682560, -922800386404265040, 2050667525342811200⟩,
   ⟨2, 7, 6, 93551260365880953440, 77750855074348462300, -31785346642813573600, -8612803606439807040⟩,
   ⟨3, 5, 4, 16815473707811051840, 6767202833631276960, -7937289598091586880, 4716535308288465760⟩,
   ⟨3, 6, 5, 30349879375073605760, 12509071904591148320, -11628491143708647040, 15790139945139646240⟩,
   ⟨3, 7, 6, 66073680634578668800, 28317626086482143365, -43548971335157262865, -2870934535479935680⟩,
   ⟨4, 5, 4, 12098938399522586080, 3076001288014216800, -4306401803219903520, 2588967750745299140⟩,
   ⟨4, 6, 5, 37117082208704882720, 2883751207513328250, 3896268298151341280, 3076001288014216800⟩,
   ⟨4, 7, 6, 99471756341296931200, 58444024472270119200, -103072879277355067954, 32745300741852057148⟩]
def cert8_29 : List Row :=
  [⟨0, 1, 0, 1195221250065600, -355336047316800, 678368817604800, -175873397156800⟩,
   ⟨0, 6, 5, 2939598209620800, 15074862613440, 872188479777600, -452245878403200⟩,
   ⟨0, 7, 6, 419942601374400, 226122939201600, -290729493259200, -64606554057600⟩,
   ⟨2, 1, 1, 1162917973036800, 1066008141950400, -323032770288000, -14132683700100⟩,
   ⟨4, 1, 1, 5620770203011200, -1292131081152000, 3876393243456000, -360436564742400⟩,
   ⟨2, 5, 4, 484549155432000, 516852432460800, -108215978046480, 96909831086400⟩,
   ⟨2, 7, 6, 16115417390783200, 11140467862936250, -7494360270681600, -4037909628600000⟩,
   ⟨3, 5, 4, 1066008141950400, 419942601374400, -495950312030400, 323032770288000⟩,
   ⟨3, 6, 5, 1938196621728000, 807581925720000, -752476335494400, 1001401587892800⟩,
   ⟨3, 7, 6, 10686849158450400, 4511832478490225, -7083907736118125, -387639324345600⟩,
   ⟨4, 5, 4, 742975371662400, 226122939201600, -323032770288000, 173630114029800⟩,
   ⟨4, 6, 5, 2390442500131200, 181705933287000, 258426216230400, 193819662172800⟩,
   ⟨4, 7, 6, 9856922868964000, 5774196862445055, -10153510297129262, 3223615410731869⟩]
def cert8_30 : List Row :=
  [⟨1, 0, 0, 28795254610426560, -8439988420297440, 16879976840594880, -4413065840678400⟩,
   ⟨2, 0, 0, 18369386561823840, 11418807862755360, -10922337955679040, -6009898875134400⟩,
   ⟨3, 0, 0, 48654050893479360, 22837615725510720, -36738773123647680, -19858796283052800⟩,
   ⟨1, 6, 5, 83178374658515968, 1985879628305280, 18202069722427968, -992939814152640⟩,
   ⟨1, 7, 6, 38724652751952960, 30781134238731840, -11915277769831680, -4205392154058240⟩,
   ⟨2, 5, 4, 24823495353816000, 29291724517502880, -2805054974981208, 8439988420297440⟩,
   ⟨2, 7, 6, 99494457969523552, 71048966334259148, -44634399194916384, -21844675911358080⟩,
   ⟨3, 5, 4, 26312905075044960, 10425868048602720, -12645380574355680, 6950578699068480⟩,
   ⟨3, 6, 5, 47164641172250400, 19362326375976480, -18048141327833280, 24327025446739680⟩,
   ⟨3, 7, 6, 34200426111255008, 15491349613010528, -21844675911358080, -1985879628305280⟩,
   ⟨4, 5, 4, 84457380776328488, 3475289349534240, -6950578699068480, 12294817271808181⟩,
   ⟨4, 6, 5, 57590509220853120, 4530287902071420, 5957638884915840, 4964699070763200⟩,
   ⟨4, 7, 6, 62058738384540000, 34752893495342400, -72324863078006332, 24787957644297384⟩]
def cert8_31 : List Row :=
  [⟨0, 6, 5, 636295355444214000, 4713298929216400, 183818658239439600, -91909329119719800⟩,
   ⟨0, 7, 6, 91909329119719800, 49489638756772200, -63629535544421400, -14139896787649200⟩,
   ⟨1, 6, 5, 1419893197028541085, -28279793575298400, 410331672842074035, -113119174301193600⟩,
   ⟨1, 7, 6, 342782111958993050, 275727987359159400, -106049225907369000, -35057390143451650⟩,
   ⟨2, 5, 4, 226238348602387200, 247448193783861000, -41005700684182680, 56559587150596800⟩,
   ⟨2, 7, 6, 1023831152357492555, 828154783255284430, -373646537542718595, -113119174301193600⟩,
   ⟨3, 5, 4, 233308296996211800, 91909329119719800, -111455657032058400, 63629535544421400⟩,
   ⟨3, 6, 5, 424196903629476000, 176748709845615000, -164688209644384800, 219168400208562600⟩,
   ⟨3, 7, 6, 306993132720830520, 138802781457213720, -197958555027088800, -21209845181473800⟩,
   ⟨4, 5, 4, 353497419691230000, 21209845181473800, -35349741969123000, 53024612953684500⟩,
   ⟨4, 6, 5, 516106232749195800, 38884716166035300, 56559587150596800, 42419690362947600⟩,
   ⟨4, 7, 6, 501966335961546600, 282797935752984000, -588620161210857148, 201515201881674576⟩]
def cert8_32 : List Row :=
  [⟨5, 2, 2, 5647400, 7180800, -860200, 1795200⟩,
   ⟨5, 3, 3, 175069400, 66026674, -86048390, 43982400⟩,
   ⟨5, 4, 4, 406612800, 101575323, -93816940, 74280835⟩,
   ⟨5, 6, 5, 448968300, 108609600, -67320000, 111615625⟩]
def cert8_33 : List Row :=
  [⟨0, 1, 0, 77968206996480, -24365064686400, 45481454081280, -11550845480960⟩,
   ⟨0, 2, 1, 144566050472640, 71470856413440, -118576648140480, -80703933557760⟩,
   ⟨0, 3, 2, 812471240214048, 363543751354884, -501768768075672, -79592544642240⟩,
   ⟨0, 6, 5, 193296179845440, 1191180940224, 56851817601600, -29238077623680⟩,
   ⟨0, 7, 6, 289132100945280, 162128375090404, -228601311041608, -35735428206720⟩,
   ⟨5, 2, 2, 121665530866848, 173561688835812, -12751821036372, 48730129372800⟩,
   ⟨5, 3, 3, 86089895225280, 34111090560960, -34684386200640, 38984103498240⟩,
   ⟨5, 4, 4, 394858983738072, -1624337645760, -73095194059200, 67631171482059⟩,
   ⟨5, 6, 5, 63349168184640, 21116389394880, -17867714103360, 23688257334000⟩]
def cert8_34 : List Row :=
  [⟨1, 0, 0, 478630910852640, -148147662882960, 273503377630080, -69642063748400⟩,
   ⟨1, 2, 1, 467234936784720, 433047014580960, -136751688815040, -9259228930185⟩,
   ⟨1, 4, 3, 1458290480332920, -398859092377200, 1117486341007400, -115415827151040⟩,
   ⟨1, 6, 5, 581194677463920, 45583896271680, 111329900509680, -22791948135840⟩,
   ⟨1, 7, 6, 649570521871440, 512818833056400, -193731559154640, -77090412812400⟩,
   ⟨5, 2, 2, 431878748057016, 456167985583919, -90999943811995, 91167792543360⟩,
   ⟨5, 3, 3, 433047014580960, 170939611018800, -199094370480720, 136751688815040⟩,
   ⟨5, 4, 4, 2108255202565200, -56979870339600, -205127533222560, 314813783626290⟩,
   ⟨5, 6, 5, 2287465853882352, 992219222521116, -854698055094000, 1068240404155382⟩]
def cert8_35 : List Row :=
  [⟨0, 2, 1, 110801726556721200, 53613738656478000, -85781981850364800, -59821645237754400⟩,
   ⟨0, 3, 2, 307385434963807200, 140672238093901800, -196583708407086000, -35742492437652000⟩,
   ⟨0, 6, 5, 396741666057937200, -238283282917680, 117950225044251600, -57187987900243200⟩,
   ⟨0, 7, 6, 57187987900243200, 32366812596318200, -39316741681417200, -10722747731295600⟩,
   ⟨1, 2, 1, 157266966725668800, 142969969750608000, -46465240168947600, -4691202132441825⟩,
   ⟨1, 4, 3, 157266966725668800, -10722747731295600, 50039489412712800, 3009894100012800⟩,
   ⟨1, 6, 5, 593499175168208400, 14296996975060800, 129812849628210000, -7148498487530400⟩,
   ⟨1, 7, 6, 218029203869677200, 172332284027055700, -64336486387773600, -26294986530661500⟩,
   ⟨5, 2, 2, 201772037224779840, 207715027422500005, -44546508332109629, 39316741681417200⟩,
   ⟨5, 3, 3, 146544218994373200, 57187987900243200, -67490235720507600, 46465240168947600⟩,
   ⟨5, 4, 4, 396741666057937200, 17871246218826000, -96504729581660400, 73718890652657250⟩,
   ⟨5, 6, 5, 717209004384971280, 264494444038624800, -179244512396666898, 253220251369074155⟩]
def cert8_36 : List Row :=
  [⟨2, 0, 0, 1353822840832, 738448822272, -984598429696, -628329261056⟩,
   ⟨2, 1, 1, 7494297948736, 6646039400448, -2338421270528, -397505909996⟩,
   ⟨2, 3, 2, 4553767737344, 2092271663104, -4042035658752, -2953795289088⟩,
   ⟨2, 7, 6, 2461496074240, 1953812508928, -984598429696, -246149607424⟩,
   ⟨5, 3, 3, 24248405045120, 10265360774378, -11614082293902, 6030665381888⟩,
   ⟨5, 4, 4, 55383661670400, 8492161456128, -11942421077324, 9908562978131⟩,
   ⟨5, 6, 5, 61559183270560, 10923355835386, -4430692933632, 10642735356471⟩]
def cert8_37 : List Row :=
  [⟨0, 1, 0, 87838526335446432, -26114156478105696, 49854298730929056, -12925188559870496⟩,
   ⟨0, 3, 2, 166180995769763520, 76477172543023824, -106830640137705120, -18992113802258688⟩,
   ⟨0, 6, 5, 218343059608141888, 303285406471040, 64098384082623072, -30862184928670368⟩,
   ⟨0, 7, 6, 52228312956211392, 28224391345023328, -37984227604517376, -7122042675847008⟩,
   ⟨2, 1, 1, 251645507879927616, 242203032538807232, -75968455209034752, -2944075849099000⟩,
   ⟨2, 3, 2, 132944796615810816, 61724369857340736, -116881663325556528, -84562698061845612⟩,
   ⟨2, 7, 6, 353091092523431808, 293849298590226288, -118700711264116800, -33236199153952704⟩,
   ⟨5, 3, 3, 304882898720340864, 111578668588269792, -136450044799108992, 111578668588269792⟩,
   ⟨5, 4, 4, 480719152414423832, -16618099576976352, -45106270280364384, 71366461621894075⟩,
   ⟨5, 6, 5, 71220426758470080, 23740142252823360, -21366128027541024, 27696832628293920⟩]
def cert8_38 : List Row :=
  [⟨1, 0, 0, 35805822444288, -18631518074208, 31121921252448, -6493853133872⟩,
   ⟨2, 0, 0, 2810340715104, 1353127010976, -1977647169888, -1407909481056⟩,
   ⟨1, 4, 3, 85119026249088, -728606852064, 22690899107136, 1947741329664⟩,
   ⟨1, 6, 5, 8535108838464, 520433465760, 1905587151552, -624520158912⟩,
   ⟨1, 7, 6, 8222848759008, 6557461668576, -2498080635648, -906166505088⟩,
   ⟨2, 3, 2, 8951455611072, 4059381032928, -7965371149632, -5828854816512⟩,
   ⟨2, 7, 6, 4892074578144, 3916261829844, -1873560476736, -520433465760⟩,
   ⟨5, 3, 3, 5308421350752, 2081733863040, -2449098662400, 1665387090432⟩,
   ⟨5, 4, 4, 104061524648328, 38205507508863, -51436092013744, 25866713584477⟩,
   ⟨5, 6, 5, 54962039832336, 24562555770804, -20609165244096, 25848233651242⟩]
def cert8_39 : List Row :=
  [⟨0, 3, 2, 92262790189440, 43292540011968, -69551949527424, -37378258589568⟩,
   ⟨0, 6, 5, 134845616430720, 473142513792, 39743971158528, -19871985579264⟩,
   ⟨0, 7, 6, 182327322048768, 102364302346532, -144095185510728, -22710840662016⟩,
   ⟨1, 4, 3, 52991961544704, -3785140110336, 17506273010304, 846676077312⟩,
   ⟨1, 6, 5, 65766809417088, 4731425137920, 12811243450368, -2365712568960⟩,
   ⟨1, 7, 6, 73337089637760, 58669671710208, -22237698148224, -8015590821888⟩,
   ⟨2, 3, 2, 83273082427392, 38324543617152, -74158863477504, -54411389086080⟩,
   ⟨2, 7, 6, 283068466452096, 226269871090224, -104091353034240, -36431973561984⟩,
   ⟨5, 3, 3, 49206821434368, 19398843065472, -22794336399744, 15140560441344⟩,
   ⟨5, 4, 4, 472627226755008, 174082066106577, -233094683294560, 117352074168016⟩,
   ⟨5, 6, 5, 55357674113664, 17979415524096, -16086845468928, 21015413320928⟩]
def cert8_40 : List Row :=
  [⟨3, 0, 0, 21888719853000, 9920991206100, -13929185361000, -2785837072200⟩,
   ⟨3, 2, 2, 17510975882400, 7959534492000, -15617749127676, -11462211965487⟩,
   ⟨5, 2, 2, 4377743970600, 5571674144400, -477572069520, 1591906898400⟩,
   ⟨3, 4, 3, 79245862841600, 31652184696838, -45334001749345, 16317045708600⟩,
   ⟨3, 6, 5, 35419928489400, 14327162085600, -13240474445436, 18746596193997⟩,
   ⟨3, 7, 6, 39609705608200, 18014231762800, -25072533649800, -1989883623000⟩,
   ⟨5, 4, 4, 7163581042800, 1989883623000, -3183813796800, 1691401079550⟩,
   ⟨5, 6, 5, 11658553806900, 2785837072200, -1591906898400, 2762441411275⟩]
def cert8_41 : List Row :=
  [⟨0, 1, 0, 602683495848000, -180805048754400, 349556427591840, -90402524377200⟩,
   ⟨0, 2, 1, 287566125161760, 142922086158240, -203190435743040, -141018875118720⟩,
   ⟨0, 6, 5, 1480879446940800, 7117405093824, 435654069855840, -220409964195840⟩,
   ⟨0, 7, 6, 215244105660000, 115753496821600, -146365991848800, -34439056905600⟩,
   ⟨3, 2, 2, 916078913688960, 418434541403040, -815480615885760, -597517637312160⟩,
   ⟨5, 2, 2, 1141654736420640, 1640500745166440, -122929467518176, 456317503999200⟩,
   ⟨3, 4, 3, 5165465809752480, 1946089528052100, -2679351955330110, 995288744571840⟩,
   ⟨3, 6, 5, 978069216119040, 404658918640800, -376398633709440, 507976089357600⟩,
   ⟨3, 7, 6, 2876063517610080, 1325700016117556, -1851877827906308, -253127068256160⟩,
   ⟨5, 4, 4, 2037867990518520, 18941481298080, -182527001599680, 300365249214735⟩,
   ⟨5, 6, 5, 1265635341280800, 544137099108480, -470093126761440, 587903400592680⟩]
def cert8_42 : List Row :=
  [⟨1, 0, 0, 9766211408717400, -2790346116776400, 5580692233552800, -1472682672743100⟩,
   ⟨3, 0, 0, 18416284370724240, 8371038350329200, -11719453690460880, -2232276893421120⟩,
   ⟨1, 2, 1, 20218466307934440, 18089647099324888, -6138761456908080, -864485510520884⟩,
   ⟨1, 4, 3, 13951730583882000, -1674207670065840, 4743588398519880, 323092708258320⟩,
   ⟨1, 6, 5, 11719453690460880, 837103835032920, 2210812692522840, -279034611677640⟩,
   ⟨1, 7, 6, 13284769804750080, 10882349855427960, -3906484563486960, -1410385849268760⟩,
   ⟨3, 2, 2, 14788834418914920, 6696830680263360, -13100337883396656, -9534311412992832⟩,
   ⟨5, 2, 2, 4464553786842240, 5859726845230440, -474358839851988, 1674207670065840⟩,
   ⟨3, 4, 3, 27628296476573520, 10818369638222252, -15220381205532950, 5859726845230440⟩,
   ⟨3, 6, 5, 15625938253947840, 6417796068585720, -5974623450038880, 8092003738651560⟩,
   ⟨3, 7, 6, 11440419078783240, 5184169364326680, -7254899903618640, -558069223355280⟩,
   ⟨5, 4, 4, 6417796068585720, 1674207670065840, -2232276893421120, 1360293731928495⟩,
   ⟨5, 6, 5, 19253388205757160, 6138761456908080, -5859726845230440, 7510681630989810⟩]
def cert8_43 : List Row :=
  [⟨0, 2, 1, 6810731356298688, 3567525948537408, -4864808111641920, -3226135905615168⟩,
   ⟨0, 6, 5, 35675259485374080, 216213693850752, 10378257304836096, -5189128652418048⟩,
   ⟨0, 7, 6, 5189128652418048, 2936902674806048, -3567525948537408, -972961622328384⟩,
   ⟨1, 2, 1, 18161950283463168, 17188988661134784, -5513449193194176, -364860608373144⟩,
   ⟨1, 4, 3, 13945783253373504, -972961622328384, 4540487570865792, 238973030045568⟩,
   ⟨1, 6, 5, 64597347859568576, 648641081552256, 19123247305374720, -8756654600955456⟩,
   ⟨1, 7, 6, 19459232446567680, 15471947269544372, -5837769733970304, -2225381755168620⟩,
   ⟨3, 2, 2, 21994785429041152, 10053936764059968, -19939907681065336, -14918188764829150⟩,
   ⟨5, 2, 2, 5189128652418048, 6162090274746432, -729721216746288, 1621602703880640⟩,
   ⟨3, 4, 3, 39900979581355360, 15874136109925670, -22614389416761083, 8432334060179328⟩,
   ⟨3, 6, 5, 23675399476657344, 9729616223283840, -9042819783993216, 12324180549492864⟩,
   ⟨3, 7, 6, 17188988661134784, 7732484472188736, -11026898386388352, -972961622328384⟩,
   ⟨5, 4, 4, 12972821631045120, 1621602703880640, -1621602703880640, 2027003379850800⟩,
   ⟨5, 6, 5, 36323900566926336, 14918744875701888, -13621462712597376, 16864668120358656⟩]
def cert8_44 : List Row :=
  [⟨2, 0, 0, 9973237924800, 6411677203537, -6301583551800, -3310600123155⟩,
   ⟨3, 0, 0, 6861724311960, 3220809370920, -5181302031480, -2800703800800⟩,
   ⟨2, 1, 1, 3920985321120, 3640914941040, -1120281520320, -52513196265⟩,
   ⟨2, 7, 6, 4061020511160, 2923234592085, -1820457470520, -840211140240⟩,
   ⟨3, 4, 3, 8402111402400, 3346841041956, -4761196461360, 1820457470520⟩,
   ⟨3, 6, 5, 6581653931880, 2800703800800, -2619481790160, 3360844560960⟩,
   ⟨3, 7, 6, 10217355752880, 4722637075045, -6404751821185, -560140760160⟩,
   ⟨5, 4, 4, 28049686722810, 8122041022320, -14396959581535, 7105450735735⟩,
   ⟨5, 6, 5, 20165067365760, 3780950131080, -1540387090440, 3594236544360⟩]
def cert8_45 : List Row :=
  [⟨0, 1, 0, 13115354224320, -3807683484480, 7615366968960, -1997858618400⟩,
   ⟨0, 6, 5, 31730695704000, 141025314240, 9307670739840, -4653835369920⟩,
   ⟨0, 7, 6, 4653835369920, 2491447218240, -2961531599040, -846151885440⟩,
   ⟨2, 1, 1, 39346062672960, 37358410524301, -11445779293895, -332777823088⟩,
   ⟨2, 7, 6, 37230682959360, 30937428311400, -12692278281600, -3384607541760⟩,
   ⟨3, 4, 3, 84681990008640, 31740715923696, -42730670214720, 19461493365120⟩,
   ⟨3, 6, 5, 21153797136000, 8884594797120, -8262424293120, 10999974510720⟩,
   ⟨3, 7, 6, 57074233824000, 24174787625181, -37765442087433, -2115379713600⟩,
   ⟨5, 4, 4, 53982908151120, 9730746682560, -5499987255360, 8122860332730⟩,
   ⟨5, 6, 5, 10576898568000, 3384607541760, -2961531599040, 3913452470160⟩]
def cert8_46 : List Row :=
  [⟨1, 0, 0, 98512934159308032, -30423112019786304, 57948784799592960, -14809133893229312⟩,
   ⟨2, 0, 0, 49256467079654016, 26076953159816832, -34769270879755776, -22874520315628800⟩,
   ⟨3, 0, 0, 166602756298829760, 78334339452306912, -126038606939114688, -68089822139521728⟩,
   ⟨1, 4, 3, 217307942998473600, -60846224039572608, 169280316672274954, -17772690414653268⟩,
   ⟨1, 6, 5, 118795008839165568, 8692317719938944, 23068073949068736, -4346158859969472⟩,
   ⟨1, 7, 6, 133282205039063808, 106920321970170968, -40564149359715072, -14297166241176168⟩,
   ⟨2, 7, 6, 98512934159308032, 70534536498254556, -44910308219684544, -20282074679857536⟩,
   ⟨3, 4, 3, 235188193045190112, 92285934891564222, -127669888732068567, 59397504419582784⟩,
   ⟨3, 6, 5, 160807877818870464, 66641102519531904, -61868849653683072, 84025737959409792⟩,
   ⟨3, 7, 6, 116114275581123456, 51760625093154432, -75333420239470848, -7243598099949120⟩,
   ⟨5, 4, 4, 288556054171047936, -2897439239979648, -28974392399796480, 43313104871330112⟩,
   ⟨5, 6, 5, 289743923997964800, 69538541759511552, -50705186699643840, 77989406209452192⟩]
def cert8_47 : List Row :=
  [⟨0, 6, 5, 15640412282352000, 69512943477120, 4587854269489920, -2293927134744960⟩,
   ⟨0, 7, 6, 2502465965176320, 1343916907224320, -1668310643450880, -417077660862720⟩,
   ⟨1, 4, 3, 6151895497725120, -417077660862720, 1981118889097920, 109757279174400⟩,
   ⟨1, 6, 5, 20780378267261184, 521347076078400, 4506725834924544, -208538830431360⟩,
   ⟨1, 7, 6, 8550092047685760, 6771536766656406, -2606735380392000, -959988574994778⟩,
   ⟨2, 7, 6, 15738487474881600, 13033612378807020, -5422009591215360, -1459771813019520⟩,
   ⟨3, 4, 3, 10948288597646400, 4155136196344848, -5630548421646720, 2606735380392000⟩,
   ⟨3, 6, 5, 10322672106352320, 4275046023842880, -3967370528765992, 5400195401292214⟩,
   ⟨3, 7, 6, 7507397895528960, 3381498012973051, -4807571709144943, -417077660862720⟩,
   ⟨5, 4, 4, 12789418054038912, 1772580058666560, -5109201345568320, 2875977593146944⟩,
   ⟨5, 6, 5, 5213470760784000, 1772580058666560, -1459771813019520, 1946362417359360⟩]
def cert8_48 : List Row :=
  [⟨4, 1, 1, 22053212341600, -8019349942400, 21109759407200, -2656564841600⟩,
   ⟨5, 2, 2, 2830358803200, 3891743354400, -336105107880, 1061384551200⟩,
   ⟨4, 3, 3, 4717264672000, 1851526383760, -2594495569600, 1061384551200⟩,
   ⟨5, 3, 3, 25345604602400, 9226159468140, -10224310793700, 12029024913600⟩,
   ⟨4, 6, 5, 7783486708800, 597028810050, 825521317600, 589658084000⟩,
   ⟨4, 7, 6, 30226034936000, 17714512706155, -31081143782718, 9856948777041⟩,
   ⟨5, 6, 5, 58793757479600, 10613845512000, -4363469821600, 10304678893300⟩]
def cert8_49 : List Row :=
  [⟨0, 1, 0, 6677237990732400, -2108601470757600, 3865769363055600, -976204384610000⟩,
   ⟨0, 2, 1, 24600350492172000, 12003175600080721, -20383147550656800, -13977375972924315⟩,
   ⟨0, 3, 2, 70461582861509568, 31657071798594819, -43758159669599322, -7028671569192000⟩,
   ⟨0, 6, 5, 16517378187601200, 23428905230640, 4920070098434400, -2460035049217200⟩,
   ⟨0, 7, 6, 2460035049217200, 1327637963069600, -1757167892298000, -351433578459600⟩,
   ⟨4, 1, 1, 34440490689040800, -12651608824545600, 32942927210889817, -4114218241530258⟩,
   ⟨5, 2, 2, 11597308089166800, 16517378187601200, -1282732561377540, 4568636519974800⟩,
   ⟨4, 3, 3, 8434405883030400, 3268332279674280, -4568636519974800, 1757167892298000⟩,
   ⟨5, 3, 3, 39857356562563584, 14408776716843600, -16082500147577424, 18977413236818400⟩,
   ⟨4, 6, 5, 13354475981464800, 1032336136725075, 1405734313838400, 1054300735378800⟩,
   ⟨4, 7, 6, 13003042403005200, 7380105147651600, -15463077452222400, 5298537029083200⟩,
   ⟨5, 6, 5, 63275963373321984, 16517378187601200, -4920070098434400, 12125951727739032⟩]
def cert8_50 : List Row :=
  [⟨1, 0, 0, 840163743900000, -245586325140000, 478247054220000, -124947428580000⟩,
   ⟨1, 2, 1, 814312551780000, 728686072242560, -232660729080000, -22920289230130⟩,
   ⟨1, 6, 5, 2838620419537500, 168032748780000, 546690099082500, -38776788180000⟩,
   ⟨1, 7, 6, 1124526857220000, 891866128140000, -336065497560000, -130776618960000⟩,
   ⟨5, 2, 2, 361916689680000, 400693477860000, -78846135966000, 77553576360000⟩,
   ⟨4, 3, 3, 1021122088740000, 397462078845000, -555800630580000, 219735133020000⟩,
   ⟨5, 3, 3, 749684571480000, 297288709380000, -345949776900000, 232660729080000⟩,
   ⟨4, 6, 5, 1667401891740000, 126832411338750, 180958344840000, 142181556660000⟩,
   ⟨4, 7, 6, 2404753972042500, 1331336394180000, -2817595818005774, 973357454552088⟩,
   ⟨5, 6, 5, 6473443240046250, 1984252605360315, -969419704500000, 1678012124647240⟩]
def cert8_51 : List Row :=
  [⟨0, 2, 1, 1023870230096313600, 483494275323259200, -739461832847337600, -531394636965192000⟩,
   ⟨0, 3, 2, 3640427484786892800, 1667852101010066400, -2332148857441603200, -426612595873464000⟩,
   ⟨0, 6, 5, 4692738554608104000, 28440839724897600, 1365160306795084800, -682580153397542400⟩,
   ⟨0, 7, 6, 682580153397542400, 366570823120902400, -455053435598361600, -113763358899590400⟩,
   ⟨1, 2, 1, 1848654582118344000, 1706450383493856000, -540375954773054400, -39106154621734200⟩,
   ⟨1, 6, 5, 12425039242267579200, 255967557524078400, 2716361521983446400, -85322519174692800⟩,
   ⟨1, 7, 6, 2559675575240784000, 2047740460192627200, -767902672572235200, -286081387821028800⟩,
   ⟨5, 2, 2, 2027837885247720000, 2147047439520694250, -456713896612544770, 398171756148566400⟩,
   ⟨4, 3, 3, 2332148857441603200, 912950955169212960, -1279837787620392000, 511935115048156800⟩,
   ⟨5, 3, 3, 1706450383493856000, 682580153397542400, -781286597148657600, 540375954773054400⟩,
   ⟨4, 6, 5, 3811072523136278400, 296851264628618700, 398171756148566400, 312849236973873600⟩,
   ⟨4, 7, 6, 5745049624429315200, 3156933209463633600, -6711285905425157212, 2325238385358622344⟩,
   ⟨5, 6, 5, 14227094139847243200, 5639366407250583750, -4095480920385254400, 5538386346516746225⟩]
def cert8_52 : List Row :=
  [⟨2, 0, 0, 8089392844051392, 4996389697796448, -4996389697796448, -2779946147646144⟩,
   ⟨2, 1, 1, 12134089266077088, 11375868617768464, -3568849784140320, -197889666729761⟩,
   ⟨4, 1, 1, 23554408575326112, -3330926465197632, 8327316162994080, 550980317551488⟩,
   ⟨2, 3, 2, 19271788834357728, 8803162800879456, -17180568083650944, -12609935903962464⟩,
   ⟨2, 7, 6, 46446803161667408, 38509347139945399, -15940862369160096, -4282619740968384⟩,
   ⟨4, 3, 3, 28002650970673912, 11076381563044770, -15702939050217408, 5948082973567200⟩,
   ⟨5, 3, 3, 26821163207496688, 10706549352420960, -10591274141183424, 12609935903962464⟩,
   ⟨4, 6, 5, 25219871807924928, 1977737588711094, 2617156508369568, 2141309870484192⟩,
   ⟨4, 7, 6, 40689325252495024, 22126868661669984, -47737422689313683, 16652270621540554⟩,
   ⟨5, 6, 5, 29502491548893312, 7375622887223328, -2379233189426880, 5670505768134064⟩]
def cert8_53 : List Row :=
  [⟨0, 1, 0, 2722314877376454360, -824943902235289200, 1567393414247049480, -403305907759474720⟩,
   ⟨0, 3, 2, 5279640974305850880, 2410014685815952020, -3382269999164685720, -659955121788231360⟩,
   ⟨0, 6, 5, 6764539998329371440, 32997756089411568, 1979865365364694080, -989932682682347040⟩,
   ⟨0, 7, 6, 989932682682347040, 531630514773853040, -659955121788231360, -164988780447057840⟩,
   ⟨2, 1, 1, 7589483900564660640, 7233182547866042528, -2309842926258809760, -135258244249763194⟩,
   ⟨4, 1, 1, 11501887949210720880, -2309842926258809760, 4949663413411735200, 133956164367698400⟩,
   ⟨2, 3, 2, 4207213901399974920, 1897370975141165160, -3733956610117624800, -2722314877376454360⟩,
   ⟨2, 7, 6, 16503683137501177800, 13745468031792250383, -5582314628964374728, -1484899024023520560⟩,
   ⟨4, 3, 3, 3382269999164685720, 1340533841132344950, -1897370975141165160, 742449512011760280⟩,
   ⟨5, 3, 3, 13490096069892634920, 4949663413411735200, -5428911163228791889, 6405906570966211561⟩,
   ⟨4, 6, 5, 5527124144976437640, 433095548673526830, 577460731564702440, 494966341341173520⟩,
   ⟨4, 7, 6, 5362135364529379800, 3052292438270570040, -6269573656988197920, 2132162701161978240⟩,
   ⟨5, 6, 5, 2227348536035280840, 742449512011760280, -659955121788231360, 859316564828426250⟩]
def cert8_54 : List Row :=
  [⟨1, 0, 0, 3552283593855360, -1434576066749280, 2550357451998720, -586987032602880⟩,
   ⟨2, 0, 0, 1366262920713600, 842528801106720, -819757752428160, -456619449817440⟩,
   ⟨1, 6, 5, 2550357451998720, 182168389428480, 497459832670080, -91084194714240⟩,
   ⟨1, 7, 6, 2823610036141440, 2254333819177440, -865299849785280, -304060473531360⟩,
   ⟨2, 3, 2, 3210717863676960, 1457347115427840, -2859564323528640, -2094936478427520⟩,
   ⟨2, 7, 6, 8660124381577760, 7187567537916220, -2960236328212800, -796986703749600⟩,
   ⟨4, 3, 3, 7623497752765440, 3017698060406160, -4292632904023200, 1571202358820640⟩,
   ⟨5, 3, 3, 3324573107069760, 1252407677320800, -1350189239293440, 1525660261463520⟩,
   ⟨4, 6, 5, 4212644005533600, 320217872042250, 455420973571200, 341565730178400⟩,
   ⟨4, 7, 6, 9685774949352320, 5261266426982335, -11374290971093514, 3971168357000133⟩,
   ⟨5, 6, 5, 10565766586851840, 2709754792748640, -819757752428160, 2015237808052560⟩]
def cert8_55 : List Row :=
  [⟨0, 3, 2, 86531386812998400, 39531452011295400, -55283941574971200, -10215510943201200⟩,
   ⟨0, 6, 5, 111769707966789600, 480729926738880, 33050182463298000, -16825547435860800⟩,
   ⟨0, 7, 6, 40261131364381200, 23101743701618400, -24637408745367600, -9614598534777600⟩,
   ⟨1, 6, 5, 225651863660932800, -3605474450541600, 64230427261400400, -17426459844284400⟩,
   ⟨1, 7, 6, 60692153250783600, 48673905082311600, -18628284661131600, -6397949760274800⟩,
   ⟨2, 3, 2, 69104926968714000, 31848357646450800, -61482827472393600, -45068430631770000⟩,
   ⟨2, 7, 6, 300411783582019200, 244663936614671580, -117997704714628880, -18628284661131600⟩,
   ⟨4, 3, 3, 191090145878704800, 76135602147270120, -108765145924671600, 39660218955957600⟩,
   ⟨5, 3, 3, 41462956181228400, 16224635027437200, -19794761689248000, 11417335760048400⟩,
   ⟨4, 6, 5, 133402554670039200, 9389256381618750, 15623722619013600, 8412773717930400⟩,
   ⟨4, 7, 6, 180036812501582400, 96595601694171165, -209239783883399246, 73269039025470927⟩,
   ⟨5, 6, 5, 37256569322263200, 12619160576895600, -10816423351624800, 14221593666025200⟩]
def cert8_56 : List Row :=
  [⟨3, 0, 0, 14454616945700400, 6783081541737600, -10904858363750400, -5878400211709200⟩,
   ⟨4, 1, 1, 478280272297615200, -176721181243798800, 465131966510072400, -59334027867895200⟩,
   ⟨3, 2, 2, 13063111581576000, 5963594417676000, -11628261796872000, -8519420596680000⟩,
   ⟨5, 2, 2, 148919472029966400, 219005905471987200, -15258282288653880, 61396624433407200⟩,
   ⟨3, 6, 5, 13971849778555200, 5793206005742400, -5392292095310400, 7241507507178000⟩,
   ⟨3, 7, 6, 925911597245535600, 387955810933232170, -616158699817115410, -31692244619649600⟩,
   ⟨4, 6, 5, 17152433467982400, 1309860916739550, 1845874462614000, 1419903432780000⟩,
   ⟨4, 7, 6, 2253766538814814800, 1320149484804849615, -2276975974588676506, 716528843255586597⟩,
   ⟨5, 6, 5, 2840135699270881200, 782821160560269600, -732840559726413600, 977848634804629700⟩]
def cert8_57 : List Row :=
  [⟨0, 1, 0, 505901567361963780, -154167677602309980, 273056986706266980, -69695321693558820⟩,
   ⟨0, 2, 1, 2493263656705500, 1244007340293060, -1768904952231060, -1223011435815540⟩,
   ⟨0, 6, 5, 12838995588003480, 61587986467392, 3774013829834220, -1905378331334940⟩,
   ⟨0, 7, 6, 1868635498499280, 1006928585567730, -1265003244770580, -304440614924040⟩,
   ⟨4, 1, 1, 524921449393459440, -194054647133478600, 510890546603423731, -65225357489458374⟩,
   ⟨3, 2, 2, 7936451892502560, 3627042498491580, -7064016809081400, -5175490453708680⟩,
   ⟨5, 2, 2, 13668333814865520, 19783390993943220, -1449504755366787, 5516673901468380⟩,
   ⟨3, 6, 5, 8487594385037460, 3516813999984600, -3272273465481720, 4403890964159820⟩,
   ⟨3, 7, 6, 147094662548452500, 61775686843168360, -97777206539784580, -5143996596992400⟩,
   ⟨4, 6, 5, 10419217596969300, 797844370145760, 1118031913427940, 871330035817080⟩,
   ⟨4, 7, 6, 463658083815094560, 271680057006194515, -468922530600931680, 147599460183824005⟩,
   ⟨5, 6, 5, 502678696024664460, 132331936945689180, -37110261164016600, 94870431796350735⟩]
def cert8_58 : List Row :=
  [⟨1, 0, 0, 156651643505448000, -46995493051634400, 91380125378178000, -23642794343877800⟩,
   ⟨3, 0, 0, 300248983385442000, 137816148274435800, -193203693656719200, -36552050151271200⟩,
   ⟨1, 2, 1, 641437851296642400, 558621702824845280, -198425415106900800, -37093251906607540⟩,
   ⟨1, 6, 5, 731676345559286400, 26108607250908000, 202187070541764000, -99212707553450400⟩,
   ⟨1, 7, 6, 211479718732354800, 169705947130902000, -62660657402179200, -23958486653774400⟩,
   ⟨3, 2, 2, 240199186708353600, 109656150453813600, -213815752012699200, -156651643505448000⟩,
   ⟨5, 2, 2, 80936682477814800, 107045289728722800, -10312899864108660, 28719467975998800⟩,
   ⟨3, 6, 5, 255864351058898400, 107045289728722800, -99519867638755200, 133153896979630800⟩,
   ⟨3, 7, 6, 185371111481446800, 84646852981891200, -117488732629086000, -10443442900363200⟩,
   ⟨4, 6, 5, 313303287010896000, 23824104116453550, 33941189426180400, 26108607250908000⟩,
   ⟨4, 7, 6, 707543256499606800, 422940145478379235, -750240645873838238, 238022031103903081⟩,
   ⟨5, 6, 5, 1303866824278473000, 315914147735986800, -248031768883626000, 368001067382225550⟩]
def cert8_59 : List Row :=
  [⟨0, 2, 1, 3529708423488000, 1694260043274240, -2541390064911360, -1805724519805440⟩,
   ⟨0, 6, 5, 18072107128258560, 37650223183872, 5365156803701760, -2682578401850880⟩,
   ⟨0, 7, 6, 2682578401850880, 1443258555381760, -1835448380213760, -423565010818560⟩,
   ⟨1, 2, 1, 15454128206300160, 14644253158645472, -4659215119004160, -276400565964766⟩,
   ⟨1, 6, 5, 70455306429880320, 8330111879431680, 10535358901731840, -1270695032455680⟩,
   ⟨1, 7, 6, 9883183585766400, 7906546868613120, -2964955075729920, -1104591106644480⟩,
   ⟨3, 2, 2, 11153878618222080, 5082780129822720, -9972355166991360, -7341793520855040⟩,
   ⟨5, 2, 2, 2541390064911360, 3106143412669440, -324733174960896, 847130021637120⟩,
   ⟨3, 6, 5, 12001008639859200, 4941591792883200, -4601078744970240, 6212286825338880⟩,
   ⟨3, 7, 6, 8612488553310720, 3923549573898240, -5506345140641280, -564753347758080⟩,
   ⟨4, 6, 5, 14683587041710080, 1138330966574880, 1553071706334720, 1270695032455680⟩,
   ⟨4, 7, 6, 20754685530109440, 12283385313738240, -22307757236444160, 7168023260006400⟩,
   ⟨5, 6, 5, 61602761914586880, 17788051426767901, -16650024737254753, 21973259345055851⟩]
def cert8_60 : List Row :=
  [⟨2, 0, 0, 32883784554946002720, 19686408243290987520, -19071207985688144160, -11075853957248357760⟩,
   ⟨3, 0, 0, 19686408243290987520, 9184060988499590160, -14764806182468240640, -7997603348836963680⟩,
   ⟨2, 1, 1, 11381204765652602160, 10458404379248337120, -3383601416815638480, -307600128801421680⟩,
   ⟨4, 1, 1, 14149605924865397280, -1538000644007108400, 4921602060822746880, 259031687411723520⟩,
   ⟨2, 7, 6, 52129046309422770240, 43198456600005359310, -17840807470482457440, -4921602060822746880⟩,
   ⟨3, 6, 5, 19071207985688144160, 7997603348836963680, -7454779592128572480, 9843204121645493760⟩,
   ⟨3, 7, 6, 35087970618889959120, 15113643914174209675, -23048012502450359215, -1538000644007108400⟩,
   ⟨4, 6, 5, 23377609788908047680, 1807150756708352370, 2460801030411373440, 1845600772808530080⟩,
   ⟨4, 7, 6, 59627906791597247040, 35066414683362071520, -61567685708730614416, 19515534432859275072⟩,
   ⟨5, 6, 5, 9535603992844072080, 3383601416815638480, -2768401159212795120, 3665568201550275020⟩]
def cert8_61 : List Row :=
  [⟨0, 1, 0, 896415937549200, -266502035487600, 508776613203600, -131905047867600⟩,
   ⟨0, 6, 5, 2204698657215600, -1615163851440, 654141359833200, -314956951030800⟩,
   ⟨0, 7, 6, 314956951030800, 169592204401200, -218047119944400, -48454915543200⟩,
   ⟨2, 1, 1, 872188479777600, 799506106462800, -242274577716000, -10599512775075⟩,
   ⟨4, 1, 1, 3561436292425200, -1259827804123200, 3294934256937600, -400390617909600⟩,
   ⟨2, 7, 6, 12126063783444800, 8460917510482375, -5790362407412400, -2665020354876000⟩,
   ⟨3, 6, 5, 1453647466296000, 605686444290000, -564357251620800, 751051190919600⟩,
   ⟨3, 7, 6, 7910056431883200, 3337482045986355, -5247338192830215, -290729493259200⟩,
   ⟨4, 6, 5, 1792831875098400, 136279449965250, 193819662172800, 145364746629600⟩,
   ⟨4, 7, 6, 8189803316481200, 4797157204764355, -8412187761542307, 2667472604762559⟩,
   ⟨5, 6, 5, 726823733148000, 242274577716000, -218047119944400, 282653674002000⟩]
def cert8_62 : List Row :=
  [⟨1, 0, 0, 51773958521418238560, -15153353713585825920, 30306707427171651840, -7927448933496288560⟩,
   ⟨2, 0, 0, 90845196025741930080, 55562296949814695040, -51773958521418238560, -29141360722108293120⟩,
   ⟨3, 0, 0, 88394563329250651200, 41761921246370460720, -66927312235004064480, -35357825331700260480⟩,
   ⟨1, 6, 5, 63138973806607608000, 5051117904528608640, 12044973464645143680, -2525558952264304320⟩,
   ⟨1, 7, 6, 70715650663400520960, 55562296949814695040, -21467251094246586720, -8245207167686405280⟩,
   ⟨2, 7, 6, 253140799280401399360, 198956762027350301450, -95971240186043564160, -36620604807832412640⟩,
   ⟨3, 6, 5, 84606224900854194720, 35357825331700260480, -32832266379435956160, 44197281664625325600⟩,
   ⟨3, 7, 6, 129610878118898154720, 56811498482508321485, -84335258360981936345, -6313897380660760800⟩,
   ⟨4, 6, 5, 104810696518968629280, 7971295443084210510, 11365015285189369440, 8839456332925065120⟩,
   ⟨4, 7, 6, 184776677631991285120, 103547917042836477120, -222154476155649839192, 76920303796285225744⟩,
   ⟨5, 6, 5, 95971240186043564160, 20204471618114434560, -8839456332925065120, 18731228895960257040⟩]
def cert8_63 : List Row :=
  [⟨0, 6, 5, 379905756338751300, 1122874156666260, 112287415666626000, -56143707833313000⟩,
   ⟨0, 7, 6, 54272250905535900, 30047280673754550, -37429138555542000, -9357284638885500⟩,
   ⟨1, 6, 5, 803381705973252675, 89829932533300800, 125365198387439025, -16843112349993900⟩,
   ⟨1, 7, 6, 205629354974452050, 164688209644384800, -61758078616644300, -22831335638355150⟩,
   ⟨2, 7, 6, 935084419309057725, 746274617811308880, -376970300890236905, -80472647894415300⟩,
   ⟨3, 6, 5, 250775228322131400, 104801587955517600, -97315760244409200, 131001984944397000⟩,
   ⟨3, 7, 6, 412254234033098400, 190338841491950700, -263875426816571100, -33686224699987800⟩,
   ⟨4, 6, 5, 308790393083221500, 23393211597213750, 33686224699987800, 26200396988879400⟩,
   ⟨4, 7, 6, 400491782544299400, 224574831333252000, -474515662849466636, 163439354074987632⟩,
   ⟨5, 6, 5, 157202381933276400, 59886621688867200, -52400793977758800, 66748630424049900⟩]
def cert8_64 : List Row :=
  [⟨6, 0, 0, 104933658618880, -2032317482310, 37892595030427, -23151324041836⟩,
   ⟨6, 1, 1, 200238277657600, 19691808281600, 32463078215680, -2603323806720⟩,
   ⟨6, 3, 3, 31773900820480, 13598962012505, -12846142053520, 15686694732800⟩,
   ⟨6, 4, 4, 2202812451840, 187739697600, 200255677440, 200255677440⟩,
   ⟨6, 5, 5, 57624757532160, 10146287656960, -4138617333760, 9941958848640⟩]
def cert8_65 : List Row :=
  [⟨0, 1, 0, 46608270049224, -14718401068176, 26983735291656, -6814074568600⟩,
   ⟨0, 2, 1, 1326490615990176, 547033906367208, -952433159062047, -747877457793999⟩,
   ⟨0, 3, 2, 2451775439272224, 1184855904671469, -1960727320098702, -1170112884919992⟩,
   ⟨0, 7, 6, 991039005257184, 555477828883376, -791511841990784, -117747208545408⟩,
   ⟨6, 1, 1, 168136158491808, 17171467912872, 26912712635352, -2453066844696⟩,
   ⟨6, 3, 3, 76045072185576, 31889868981048, -29725398235728, 39249069515136⟩,
   ⟨6, 4, 4, 260025085537776, 29436802136352, 9812267378784, 29436802136352⟩,
   ⟨6, 5, 5, 49061336893920, 12265334223480, -4906133689392, 10221111852900⟩]
def cert8_66 : List Row :=
  [⟨1, 0, 0, 73486793120000, -8840641893308, 29280858480000, -10251584330376⟩,
   ⟨6, 0, 0, 347532020000, 1616428000, 102128860000, -51431800000⟩,
   ⟨1, 2, 1, 137396380000, 126375280000, -39675960000, -2709353750⟩,
   ⟨1, 4, 3, 73423735140000, -4886755740000, 28100670500760, -116291040240⟩,
   ⟨1, 7, 6, 400433300000, 317407680000, -124905800000, -42658140000⟩,
   ⟨6, 3, 3, 229973620000, 95516200000, -88946760000, 119027880000⟩,
   ⟨6, 4, 4, 282140160000, 21674830000, 30124340000, 23511680000⟩,
   ⟨6, 5, 5, 5508453830000, 1689902000000, -1723690454250, 2177096864375⟩]
def cert8_67 : List Row :=
  [⟨0, 2, 1, 3222541836645248, 1328011722675456, -2312994586385743, -1817139007364135⟩,
   ⟨0, 3, 2, 5656714402831232, 2766630313170445, -4758319817352090, -3249589458204604⟩,
   ⟨0, 7, 6, 2505430586209408, 1468405868951424, -1703427592996480, -537189169871744⟩,
   ⟨1, 2, 1, 11652202694912, 10747177242880, -3393845445120, -240397385696⟩,
   ⟨1, 4, 3, 177780937233536, -1583794541056, 47400708050176, 4078568648960⟩,
   ⟨1, 7, 6, 16120765864320, 12896612691456, -4864511804672, -1780105208960⟩,
   ⟨6, 3, 3, 19571175400192, 8088664977536, -7533005968384, 10124972244608⟩,
   ⟨6, 4, 4, 920184628353536, 120004253786040, 4242306806400, 113637258320768⟩,
   ⟨6, 5, 5, 9785587700096, 3337281354368, -2884768628352, 3775653057696⟩]
def cert8_68 : List Row :=
  [⟨2, 0, 0, 7667102226745728, 3538662566190336, -5307993849285504, -3911153362631424⟩,
   ⟨6, 0, 0, 38335511133728640, 244014346251108, 11323463268330270, -5897770943650560⟩,
   ⟨2, 1, 1, 85707943275921408, 73224008818058875, -27070285651795601, -6029342598418432⟩,
   ⟨6, 1, 1, 117446752308083328, 13564873170396288, 17938867989423744, -2359108377460224⟩,
   ⟨2, 3, 2, 32840704203345792, 14744427359126400, -29142204846363648, -21231975397142016⟩,
   ⟨2, 5, 4, 25360415057697408, 30668408906982912, -2801441198234016, 8846656415475840⟩,
   ⟨2, 7, 6, 12975096076031232, 10615987698571008, -4718216754920448, -1179554188730112⟩,
   ⟨6, 3, 3, 25360415057697408, 10615987698571008, -9922132293435648, 12975096076031232⟩,
   ⟨6, 4, 4, 31258186001347968, 2285386240664592, 3538662566190336, 2359108377460224⟩,
   ⟨6, 5, 5, 32437740190078080, 6487548038015616, -2948885471825280, 6241807582030176⟩]
def cert8_69 : List Row :=
  [⟨0, 1, 0, 6151960316784038400, -1845588095035211520, 3537377182150822080, -914249658188739040⟩,
   ⟨0, 3, 2, 11688724601889672960, 5333529881783304720, -7459251884100646560, -1384191071276408640⟩,
   ⟨0, 7, 6, 7151653868261444640, 4229472717789026400, -4383271725708627360, -1845588095035211520⟩,
   ⟨2, 1, 1, 38498099697129788800, 33241561090645053249, -12073399329669702563, -2484847671411257936⟩,
   ⟨6, 1, 1, 27288875317858295008, 2999080654432218720, 4280299623329455488, -538296527718603360⟩,
   ⟨2, 3, 2, 16447860394747649504, 7536151388060447040, -15197273807711266880, -11611825097929872480⟩,
   ⟨2, 5, 4, 6767156348462442240, 9535538491015259520, -776684989993984848, 2614583134633216320⟩,
   ⟨2, 7, 6, 14768634899574140928, 12053366799699464526, -5690563293025235520, -999693551477406240⟩,
   ⟨6, 3, 3, 9920036010814261920, 4152573213829225920, -3863069198921741760, 5152266765306632160⟩,
   ⟨6, 4, 4, 12227021129608276320, 937212704510068350, 1307291567316608160, 999693551477406240⟩,
   ⟨6, 5, 5, 26376529858211564640, 4998467757387031200, -2076286606914612960, 4761360953510979720⟩]
def cert8_70 : List Row :=
  [⟨1, 0, 0, 13959089365240000, -1676259326135006, 5560417538540000, -1947563319633332⟩,
   ⟨2, 0, 0, 9283439900000, 4634739920000, -6589148320000, -4553183780000⟩,
   ⟨6, 0, 0, 51345100680000, 134016576000, 15397946180000, -7943274140000⟩,
   ⟨1, 4, 3, 13924720518700000, -940614882740000, 5357948904526070, -28199624147180⟩,
   ⟨1, 7, 6, 26049471960000, 20828409520000, -7873473840000, -2872487640000⟩,
   ⟨2, 3, 2, 29539486960000, 13499378020000, -26302222520000, -19278842860000⟩,
   ⟨2, 5, 4, 6784589160000, 8152675040000, -892047834000, 2205689480000⟩,
   ⟨2, 7, 6, 16291390020000, 13172189113750, -6128466340000, -1577486780000⟩,
   ⟨6, 3, 3, 31591615780000, 13094536280000, -12184668840000, 16389110440000⟩,
   ⟨6, 4, 4, 42871344260000, 2797247022500, 5472343520000, 2792012000000⟩,
   ⟨6, 5, 5, 1116293615450000, 342216910840000, -348857593772750, 440775281238125⟩]
def cert8_71 : List Row :=
  [⟨0, 3, 2, 77018749641812160, 35256179008425690, -49247565876735660, -8886778804824480⟩,
   ⟨0, 7, 6, 1960899591412362636, 1190671463481373106, -1133915413046892088, -579121752114395280⟩,
   ⟨1, 4, 3, 38879657271107100, -2591977151407140, 12959885757035700, 545679400296240⟩,
   ⟨1, 7, 6, 2798198000014637808, 2180893282687360663, -849057658310938860, -335928523409520021⟩,
   ⟨2, 3, 2, 61466886733369320, 28141466215277520, -54645894229666320, -39990504621710160⟩,
   ⟨2, 5, 4, 39249939721308120, 54801802629750960, -4387847034882087, 15181580458241820⟩,
   ⟨2, 7, 6, 3704877363262609800, 2681173799454128823, -1731318896911567028, -643180615999171740⟩,
   ⟨6, 3, 3, 65539993685580540, 27030618864674460, -25135643972469240, 34065985418493840⟩,
   ⟨6, 4, 4, 80351291693621340, 6202231040867085, 8516496354623460, 6665084103618360⟩,
   ⟨6, 5, 5, 1044566792017077420, 426935665081776060, -405829565420317920, 496394481365317395⟩]
def cert8_72 : List Row :=
  [⟨3, 0, 0, 119176320561076800, 54338006927322000, -75921970712767200, -13913986664491200⟩,
   ⟨6, 0, 0, 486989533257192000, -9056775773479100, 172547738171142526, -102356012252779108⟩,
   ⟨6, 1, 1, 907395190642987200, 15426376519327200, 199486919715148800, -3629735651606400⟩,
   ⟨3, 2, 2, 94978082883700800, 43254349848309600, -84598312511563200, -62007984048276000⟩,
   ⟨3, 4, 3, 293841743512816800, 116912956935824280, -166967839973894400, 60495594193440000⟩,
   ⟨3, 5, 4, 124015968096552000, 46279129557981600, -50140171893268800, 57773292454735200⟩,
   ⟨3, 7, 6, 251283547931371200, 115311204729547945, -157662792443773285, -12099118838688000⟩,
   ⟨6, 4, 4, 124620924038486400, 9565865831837700, 13309030722556800, 10284251012884800⟩,
   ⟨6, 5, 5, 234420427499580000, 59588160280538400, -18753634199966400, 45094424171693400⟩]
def cert8_73 : List Row :=
  [⟨0, 1, 0, 118662965036709600, -35729196714023358, 64585458292118400, -16592970535622676⟩,
   ⟨0, 2, 1, 9482785542890400, 5894704526661600, -5638413025502400, -3102476066664000⟩,
   ⟨0, 7, 6, 5382121524343200, 2776491262558000, -3588081016228800, -768874503477600⟩,
   ⟨6, 1, 1, 17684113579984800, 1281457505796000, 3371218976786400, -512583002318400⟩,
   ⟨3, 2, 2, 22553652102009600, 10251660046368000, -20017715143171200, -14608615566074400⟩,
   ⟨3, 4, 3, 131964970001162900, 51011050341364995, -71505328823416800, 26141733118238400⟩,
   ⟨3, 5, 4, 255930033245436600, 104310640971794400, -100082117059484930, 121173029153574770⟩,
   ⟨3, 7, 6, 173486732116293400, 73222799057539000, -115074884020480800, -6407287528980000⟩,
   ⟨6, 4, 4, 32549020647218400, 2146441322208300, 4100664018547200, 2050332009273600⟩,
   ⟨6, 5, 5, 148990162036080000, 38700016675039200, -11276826051004800, 28263204658017200⟩]
def cert8_74 : List Row :=
  [⟨1, 0, 0, 4902477062778464400, -1481324004580543200, 2821569532534368000, -726946039284896200⟩,
   ⟨3, 0, 0, 14155332947005115684, 6392231390405195806, -8887944027483259200, -1551863242893902400⟩,
   ⟨6, 0, 0, 12026940132427743600, 72890546257137840, 3526961915667960000, -1798750576990659600⟩,
   ⟨1, 2, 1, 15024857760745509600, 14495813473395315600, -4549780871211668400, -171939393388813050⟩,
   ⟨1, 4, 3, 30950933319353486155, -458505049036834800, 8429438978446424400, 692592261272408690⟩,
   ⟨1, 7, 6, 20244761395934090400, 16722320044167103884, -5290442873501940000, -2582662376124354132⟩,
   ⟨3, 2, 2, 7441889642059395600, 3385883439041241600, -6612125444004880800, -4831937824465105200⟩,
   ⟨3, 4, 3, 5995835256635532000, 2341902712003525440, -3280074581571202800, 1304975908797145200⟩,
   ⟨3, 5, 4, 35234028653036779643, 12802871753874694800, -14220687717601233253, 16720327695406702345⟩,
   ⟨3, 7, 6, 13660288510390367201, 6277800332173800401, -8782135170013220400, -1128627813013747200⟩,
   ⟨6, 4, 4, 9769684506400249200, 742866353487564075, 1058088574700388000, 811201240603630800⟩,
   ⟨6, 5, 5, 4373432775428270400, 1199167051327106400, -775931621446951200, 1210923591045999600⟩]
def cert8_75 : List Row :=
  [⟨0, 2, 1, 3391682793642000, 1658156032447200, -2411863319923200, -1693857956590800⟩,
   ⟨0, 7, 6, 17746360651459440, 9900591230838880, -13943584818306000, -2185751133680400⟩,
   ⟨1, 2, 1, 20953062591832800, 18349012879790672, -6481882672293600, -1167535772298781⟩,
   ⟨1, 4, 3, 18842682186900000, -3014829149904000, 6858736316031600, 452224372485600⟩,
   ⟨1, 7, 6, 31666453090220520, 26296949741679783, -8215409433488400, -4011236462494089⟩,
   ⟨3, 2, 2, 10778014210906800, 4899097368594000, -9583983192326400, -7009477773526800⟩,
   ⟨3, 4, 3, 8743004534721600, 3399219866516760, -4748355911098800, 1884268218690000⟩,
   ⟨3, 5, 4, 37737525953298600, 15224887207015200, -14826057385183265, 17811842836627385⟩,
   ⟨3, 7, 6, 8366150890983600, 3768536437380000, -5351321741079600, -452224372485600⟩,
   ⟨6, 4, 4, 23289555183008400, 1300145070896100, 3391682793642000, 1356673117456800⟩,
   ⟨6, 5, 5, 7386331417264800, 1658156032447200, -753707287476000, 1519976363076600⟩]
def cert8_76 : List Row :=
  [⟨2, 0, 0, 250487410036762080, 123255709700628960, -197840736359156814, -135884165514323646⟩,
   ⟨3, 0, 0, 640134492316169760, 292803310371770640, -409527035456928480, -75543822074579040⟩,
   ⟨6, 0, 0, 823030061549361120, 3975990635504160, 242535428765753760, -123255709700628960⟩,
   ⟨2, 1, 1, 326031232111341120, 295406237252928608, -95423775252099840, -9422444615051314⟩,
   ⟨6, 1, 1, 1981481804637819120, -3975990635504160, 513846437037055920, -99399765887604000⟩,
   ⟨2, 5, 4, 131207690971637280, 147111653513653920, -25446340067226624, 31807925084033280⟩,
   ⟨2, 7, 6, 282295335120795360, 227376964467894150, -107351747158612320, -27831934448529120⟩,
   ⟨3, 4, 3, 413503026092432640, 161425219801468896, -226631466223737120, 87471793981091520⟩,
   ⟨3, 5, 4, 302175288298316160, 119279719065124800, -140562963055176480, 91447784616595680⟩,
   ⟨3, 7, 6, 447258540085320600, 200677255840429886, -286817173597477838, -23855943813024960⟩,
   ⟨6, 4, 4, 667966426764698880, 51190879432116060, 71567831439074880, 55663868897058240⟩,
   ⟨6, 5, 5, 1027943082990745740, 270367363214282880, -99399765887604000, 213556289024612625⟩]
def cert8_77 : List Row :=
  [⟨0, 1, 0, 167725864313280, -51344652340800, 99266327858880, -25482160791360⟩,
   ⟨0, 7, 6, 61613582808960, 33088775952960, -41075721872640, -10268930468160⟩,
   ⟨2, 1, 1, 201955632540480, 184840748426880, -58190605986240, -4278721028400⟩,
   ⟨6, 1, 1, 414180195549120, 13691907290880, 88734091481280, -6845953645440⟩,
   ⟨2, 5, 4, 65036559631680, 75305490099840, -15061098019968, 13691907290880⟩,
   ⟨2, 7, 6, 308864224833200, 208577986141495, -154033957022400, -75305490099840⟩,
   ⟨3, 4, 3, 205378609363200, 80439955333920, -112958235149760, 44498698695360⟩,
   ⟨3, 5, 4, 464454265276144, 171148841136000, -188871429150395, 215270383153859⟩,
   ⟨3, 7, 6, 445954619424664, 204904988435224, -280684099463040, -23960837759040⟩,
   ⟨6, 4, 4, 345877591144560, 26119814779470, 37652745049920, 27383814581760⟩,
   ⟨6, 5, 5, 678640853829012, 174571817958720, -54767629163520, 131288398448471⟩]
def cert8_78 : List Row :=
  [⟨1, 0, 0, 11371956007830660, -3446047275100200, 6547489822690380, -1684734223382320⟩,
   ⟨2, 0, 0, 10338141825300600, 5169070912650300, -8270513460240480, -5604361094768220⟩,
   ⟨3, 0, 0, 69023116472487660, 31161366379388475, -43101366276616910, -6892094550200400⟩,
   ⟨6, 0, 0, 28257587655821640, 137841891004008, 8270513460240480, -4135256730120240⟩,
   ⟨1, 4, 3, 54676442046094560, -9993537097790580, 20331678923091180, 1438787312884440⟩,
   ⟨1, 7, 6, 37906520026102200, 31414825151866613, -9993537097790580, -4713844217720679⟩,
   ⟨2, 5, 4, 18264050558031060, 26189959290761520, -2015937655933617, 7236699277710420⟩,
   ⟨2, 7, 6, 9648932370280560, 7667455187097945, -3790652002610220, -1033814182530060⟩,
   ⟨3, 4, 3, 14128793827910820, 5461984931033817, -7581304005220440, 3101442547590180⟩,
   ⟨3, 5, 4, 59258761310172780, 21710097833131260, -23789948075290855, 28303647039496075⟩,
   ⟨3, 7, 6, 13439584372890780, 6021514185964560, -8615118187750500, -689209455020040⟩,
   ⟨6, 4, 4, 23088516743171340, 1809174819427605, 2412233092570140, 2067628365060120⟩,
   ⟨6, 5, 5, 9304327642770540, 3101442547590180, -2756837820080160, 3589632578229375⟩]
def cert8_79 : List Row :=
  [⟨0, 7, 6, 2673653688921600, 1384706944051200, -1703796316992000, -432306528192000⟩,
   ⟨1, 4, 3, 1805515500096000, -305157549312000, 991762035264000, -58890053376000⟩,
   ⟨1, 7, 6, 3764576000908800, 3119573092187003, -1021003276034873, -446487505510472⟩,
   ⟨2, 5, 4, 483166119744000, 559455507072000, -63574489440000, 152578774656000⟩,
   ⟨2, 7, 6, 1144340809920000, 928187545824000, -432306528192000, -101719183104000⟩,
   ⟨3, 4, 3, 1652936725440000, 649731282076800, -915472647936000, 356017140864000⟩,
   ⟨3, 5, 4, 5095302879744000, 1947667591132571, -2406046526222185, 1500357950784000⟩,
   ⟨3, 7, 6, 1602077133888000, 734787256896000, -1017191831040000, -101719183104000⟩,
   ⟨6, 4, 4, 2695558352256000, 211385177388000, 279727753536000, 228868161984000⟩,
   ⟨6, 5, 5, 1118911014144000, 381446936640000, -330587345088000, 432306528192000⟩]
def cert8_80 : List Row :=
  [⟨6, 0, 0, 2526499440774400, -21462570708600, 818855918356700, -445318246755200⟩,
   ⟨4, 1, 1, 999694023328000, -190850677180800, 581640159027200, -38265799936000⟩,
   ⟨6, 1, 1, 4553865937044320, 418053864300800, 768461100559520, -72705019878400⟩,
   ⟨4, 3, 3, 1028418997699600, 401459917241500, -554375776572800, 254467569574400⟩,
   ⟨6, 3, 3, 1136015935600000, 472582629209600, -439437693676800, 590728286512000⟩,
   ⟨4, 5, 4, 1898720805962760, 336260716937600, -917900875964800, 466815319736545⟩,
   ⟨4, 7, 6, 1435924142598400, 858442459624880, -1530481939284324, 486661806167688⟩,
   ⟨6, 5, 5, 572552031542400, 190850677180800, -163586294726400, 215843027764000⟩]
def cert8_81 : List Row :=
  [⟨0, 1, 0, 1464796294121160, -445001405808960, 852919361133840, -219410415364140⟩,
   ⟨0, 2, 1, 4880843842248920, 3184767342390372, -3084776469214844, -1583611873986736⟩,
   ⟨0, 3, 2, 5678450177913240, 2574985437455340, -3578552971713720, -611876932987320⟩,
   ⟨0, 7, 6, 519168306777120, 287396741251620, -352292779598760, -92708626210200⟩,
   ⟨4, 1, 1, 3949387476554520, -1205212140732600, 3290670681987864, -369705293467776⟩,
   ⟨6, 1, 1, 2187923578560720, 185417252420400, 392228803197000, -55625175726120⟩,
   ⟨4, 3, 3, 1798547348477880, 701804300411214, -982711437828120, 389376230082840⟩,
   ⟨6, 3, 3, 2391882556223160, 982711437828120, -913997985460560, 1242295591216680⟩,
   ⟨4, 5, 4, 9283286201232680, 1538963195089320, -4635431310510000, 2319268602781585⟩,
   ⟨4, 7, 6, 3022301214452520, 1798547348477880, -3226260192114960, 1029778894211760⟩,
   ⟨6, 5, 5, 1205212140732600, 407917955324880, -352292779598760, 461997987280830⟩]
def cert8_82 : List Row :=
  [⟨1, 0, 0, 363134739693600, -15099642754560, 122999024816640, -50985071819920⟩,
   ⟨6, 0, 0, 7945305177600, 34679059968, 2337273630720, -1175762649600⟩,
   ⟨1, 2, 1, 3135367065600, 2878837032960, -912106782720, -69476883840⟩,
   ⟨1, 7, 6, 4332507217920, 3463155440640, -1311153500160, -477011727360⟩,
   ⟨4, 3, 3, 166910642226720, 62199749803172, -82550483605070, 41429600271360⟩,
   ⟨6, 3, 3, 5251739834880, 2173379443200, -2022898590720, 2722068679680⟩,
   ⟨4, 5, 4, 712522965750120, 162376384826880, -200093425459200, 139088727083565⟩,
   ⟨4, 7, 6, 340956916715520, 189624230248124, -421730454387856, 147939883984772⟩,
   ⟨6, 5, 5, 2636558668800, 897855114240, -769590097920, 1010680823040⟩]
def cert8_83 : List Row :=
  [⟨0, 2, 1, 2341213477838144, 1254332606826204, -1449344068251431, -957827207837683⟩,
   ⟨0, 3, 2, 4023984123021408, 1902899943774417, -2866422520538430, -1060395865008480⟩,
   ⟨0, 7, 6, 1193196865180320, 668476415006400, -952545355778016, -141654400183296⟩,
   ⟨1, 2, 1, 58351954620960, 53522827341984, -16901945476416, -1257585228900⟩,
   ⟨1, 7, 6, 80485454649600, 64388363719680, -24548063668128, -8687694663648⟩,
   ⟨4, 3, 3, 74046618277632, 28974763673856, -40645154598048, 16097090929920⟩,
   ⟨6, 3, 3, 97789827399264, 40645154598048, -37828163685312, 50705836429248⟩,
   ⟨4, 5, 4, 991933772005904, 367013673202176, -488949136996320, 246229005749818⟩,
   ⟨4, 7, 6, 123545172887136, 73241763731136, -131593718352096, 42069128026464⟩,
   ⟨6, 5, 5, 62778654626688, 14487381836928, -6036409098720, 12676459107312⟩]
def cert8_84 : List Row :=
  [⟨2, 0, 0, 7349414630021100, 3890866568834700, -5187822091779600, -3413040849855000⟩,
   ⟨6, 0, 0, 38476347180698700, 201748636902540, 11240281198855800, -5620140599427900⟩,
   ⟨2, 1, 1, 24961564660687200, 22767187336851860, -7349414630021100, -691048300898305⟩,
   ⟨4, 1, 1, 15131147767690500, -864637015296600, 4755503584131300, 273043267988400⟩,
   ⟨6, 1, 1, 86824610840167200, 9943325675910900, 13318884151965000, -1729274030593200⟩,
   ⟨2, 3, 2, 23777517920656500, 10807962691207500, -21206360480432400, -15563466275338800⟩,
   ⟨2, 5, 4, 5620140599427900, 6484777614724500, -778173313766940, 1729274030593200⟩,
   ⟨2, 7, 6, 28222833910225500, 23258804254337925, -9943325675910900, -2593911045889800⟩,
   ⟨4, 3, 3, 33288525088919100, 12959437596585325, -18186123052525450, 6917096122372800⟩,
   ⟨6, 3, 3, 25506791951249700, 10375644183559200, -9714451171861800, 12969555229449000⟩,
   ⟨4, 5, 4, 10375644183559200, 2593911045889800, -3458548061186400, 2161592538241500⟩,
   ⟨4, 7, 6, 30262295535381000, 16860421798283700, -35339887877893677, 12153808754717274⟩,
   ⟨6, 5, 5, 12537236721800700, 4323185076483000, -3890866568834700, 5007689380259475⟩]
def cert8_85 : List Row :=
  [⟨0, 1, 0, 4326163782043849200, -1272401112365838000, 2544802224731676000, -664476136457715400⟩,
   ⟨0, 3, 2, 7252686340485276600, 3365932395277629315, -5405548318747312890, -2926522558441427400⟩,
   ⟨0, 7, 6, 6479424185910202800, 3639935322204727000, -4071683559570681600, -1399641223602421800⟩,
   ⟨2, 1, 1, 12734162027153330400, 10975129595565415480, -3944443448334097800, -790896483802834640⟩,
   ⟨4, 1, 1, 6362005561829190000, -1272401112365838000, 3817203337097514000, -267873918392808000⟩,
   ⟨6, 1, 1, 6998206118012109000, 636200556182919000, 1262613411501485400, -254480222473167600⟩,
   ⟨2, 3, 2, 6489245673065773800, 2926522558441427400, -5759289245445372000, -4198923670807265400⟩,
   ⟨2, 5, 4, 1526881334839005600, 1781361557312173200, -178136155731217320, 508960444946335200⟩,
   ⟨2, 7, 6, 8152663980274959600, 6594553671447657825, -3181002780914595000, -636200556182919000⟩,
   ⟨4, 3, 3, 5216844560699935800, 2067651807594486750, -2926522558441427400, 1145161001129254200⟩,
   ⟨6, 3, 3, 6998206118012109000, 2926522558441427400, -2739404747799392400, 3562723114624346400⟩,
   ⟨4, 5, 4, 2672042335968259800, 763440667419502800, -1145161001129254200, 620295542278346025⟩,
   ⟨4, 7, 6, 8397847341614530800, 4707884115753600600, -9456746016940986218, 3199915604960957316⟩,
   ⟨6, 5, 5, 3562723114624346400, 1145161001129254200, -1017920889892670400, 1336021167984129900⟩]
def cert8_86 : List Row :=
  [⟨1, 0, 0, 846953665110000, -372659612648400, 643684785483600, -143041063440800⟩,
   ⟨2, 0, 0, 203268879626400, 101634439813200, -146805301952400, -101040086364000⟩,
   ⟨6, 0, 0, 1038929829201600, 7528477023200, 304903319439600, -158098017487200⟩,
   ⟨1, 7, 6, 564635776740000, 451708621392000, -169390733022000, -63106351518000⟩,
   ⟨2, 3, 2, 643684785483600, 293610603904800, -571768018130400, -417830474787600⟩,
   ⟨2, 5, 4, 1075939962748000, 1569953943466475, -110783670678555, 440415905857200⟩,
   ⟨2, 7, 6, 4613369932116400, 2976297554190275, -2439226555516800, -1264784139897600⟩,
   ⟨4, 3, 3, 5646091402155400, 2112001492362660, -2829584346821775, 1332540433106400⟩,
   ⟨6, 3, 3, 688855647622800, 282317888370000, -264382398991200, 350074181578800⟩,
   ⟨4, 5, 4, 271025172835200, 79049008743600, -112927155348000, 62109935441400⟩,
   ⟨4, 7, 6, 1761663623428800, 982466251527600, -2134756164185747, 742913026992714⟩,
   ⟨6, 5, 5, 338781466044000, 112927155348000, -101634439813200, 131748347906000⟩]
def cert8_87 : List Row :=
  [⟨0, 3, 2, 958744448536089600, 450022904414899200, -722171143053158400, -385988024735308800⟩,
   ⟨0, 7, 6, 199219625669836800, 112752774250636800, -136963492648012800, -37353679813094400⟩,
   ⟨1, 7, 6, 2042386576952601600, 1682927893736646025, -547853970592051200, -251916049356314175⟩,
   ⟨2, 3, 2, 859134635701171200, 398439251339673600, -764112116878387200, -560305197196416000⟩,
   ⟨2, 5, 4, 672366236635699200, 946293221931724800, -75329920956407040, 261475758691660800⟩,
   ⟨2, 7, 6, 6198862435674854400, 5050121255591025600, -2440440414455500800, -373536798130944000⟩,
   ⟨4, 3, 3, 5555952827992627200, 2095712209615579580, -2888096841547870550, 1070805487975372800⟩,
   ⟨6, 3, 3, 921390768722995200, 385988024735308800, -357423446054707200, 485597837570227200⟩,
   ⟨4, 5, 4, 361085571526579200, 99609812834918400, -149414719252377600, 82489376253916800⟩,
   ⟨4, 7, 6, 1506598419128140800, 834232182492441600, -1726367829575520071, 591818806470696402⟩,
   ⟨6, 5, 5, 1382086153084492800, 273926985296025600, -112061039439283200, 254212543172448000⟩]
def cert8_88 : List Row :=
  [⟨3, 0, 0, 2344503252000, 1113146502000, -1792855428000, -965383692000⟩,
   ⟨6, 0, 0, 3447798900000, 32179456400, 999861681000, -517169835000⟩,
   ⟨4, 1, 1, 3171974988000, -896427714000, 2447937219000, -250419078000⟩,
   ⟨6, 1, 1, 4467536127600, 0, 1235185656600, -379257879000⟩,
   ⟨3, 2, 2, 2137635318000, 965383692000, -1894474764000, -1379119560000⟩,
   ⟨3, 5, 4, 1275685593000, 517169835000, -592210164000, 379257879000⟩,
   ⟨3, 7, 6, 1666258230000, 753498837000, -1068817659000, -103433967000⟩,
   ⟨4, 5, 4, 17256964684050, 3964968735000, -9085196604115, 4428419736535⟩,
   ⟨4, 7, 6, 9205623063000, 5552579330010, -9741173141668, 3068443481766⟩,
   ⟨6, 5, 5, 5964692097000, 1517031516000, -482691846000, 1152139465750⟩]
def cert8_89 : List Row :=
  [⟨0, 1, 0, 678414315178080, -201690742350240, 385045962668640, -99826731062240⟩,
   ⟨0, 2, 1, 330039396573120, 165019698286560, -238361786413920, -164054670811200⟩,
   ⟨0, 7, 6, 238361786413920, 128348654222880, -165019698286560, -36671044063680⟩,
   ⟨4, 1, 1, 3263722921667520, -1191808932069600, 3117038745412800, -389871100045440⟩,
   ⟨6, 1, 1, 825098491432800, 55006566095520, 157967574428160, -18335522031840⟩,
   ⟨3, 2, 2, 1026789233783040, 476723572827840, -918706156542720, -678414315178080⟩,
   ⟨3, 5, 4, 605072227050720, 238361786413920, -281504191194720, 183355220318400⟩,
   ⟨3, 7, 6, 792536596619040, 361472802119170, -507662624956570, -55006566095520⟩,
   ⟨4, 5, 4, 9165558574181880, 1081795799878560, -2365282342107360, 1737015407299575⟩,
   ⟨4, 7, 6, 4482147934105920, 2637214426929140, -4608824191405348, 1457616995991716⟩,
   ⟨6, 5, 5, 2640315172584960, 495059094859680, -201690742350240, 470611732150560⟩]
def cert8_90 : List Row :=
  [⟨1, 0, 0, 2065666733215800, -622529700421200, 1188465791713200, -306548716116500⟩,
   ⟨3, 0, 0, 7614113263585400, 3442266500658700, -4782159971417400, -820607332373400⟩,
   ⟨6, 0, 0, 5065128017063400, 20750990014040, 1499730641923800, -764013723244200⟩,
   ⟨1, 2, 1, 7413762795925200, 7197669304835688, -2235447560603400, -57401346360624⟩,
   ⟨1, 7, 6, 5489580085532400, 4522836102158092, -1499730641923800, -656618696911116⟩,
   ⟨3, 2, 2, 3140945306670600, 1443137032794600, -2787979902364800, -2037369928651200⟩,
   ⟨3, 5, 4, 8614251888533720, 3140945306670600, -3478932452460920, 4074920633888000⟩,
   ⟨3, 7, 6, 2433525192555600, 1100596767012600, -1556324251053000, -141484022823000⟩,
   ⟨4, 5, 4, 14127560378857640, -141484022823000, -2603306019943200, 2416771552343005⟩,
   ⟨4, 7, 6, 4018146248173200, 2263744365168000, -4668972753159000, 1593327764714400⟩,
   ⟨6, 5, 5, 1669511469311400, 565936091292000, -481045677598200, 634320035656450⟩]
def cert8_91 : List Row :=
  [⟨0, 2, 1, 402731128800, 201365564400, -287665092000, -198337510800⟩,
   ⟨0, 7, 6, 297253928400, 159813940000, -201365564400, -47944182000⟩,
   ⟨1, 2, 1, 2928086990400, 2560219318800, -910939458000, -169058668350⟩,
   ⟨1, 7, 6, 1131482695200, 901350621600, -345198110400, -124090824000⟩,
   ⟨3, 2, 2, 1284904077600, 584919020400, -1141576207200, -834228766800⟩,
   ⟨3, 5, 4, 13262225399280, 5712594963586, -6335010440390, 3269793212400⟩,
   ⟨3, 7, 6, 997238985600, 455217391200, -632863202400, -57533018400⟩,
   ⟨4, 5, 4, 27707424990960, 5047690224947, -5477677644300, 4832847534945⟩,
   ⟨4, 7, 6, 1735579388400, 1026005494800, -1850645425200, 593032651200⟩,
   ⟨6, 5, 5, 28766509200000, 5082083292000, -2080777498800, 4978204231000⟩]
def cert8_92 : List Row :=
  [⟨2, 0, 0, 676108414885366320, 329466110902145395, -560631226748895120, -384733029719682225⟩,
   ⟨3, 0, 0, 966605563360164000, 448533127108151880, -712754284264949920, -367310114076862320⟩,
   ⟨6, 0, 0, 1391912011238636160, 12888074178135520, 405974336611268880, -212653223939236080⟩,
   ⟨2, 1, 1, 541299115481691840, 502634892947285280, -154656890137626240, -7249541725201230⟩,
   ⟨4, 1, 1, 541299115481691840, -38664222534406560, 173989001404829520, 10174795403791200⟩,
   ⟨6, 1, 1, 1913815396151848800, 0, 504107297052160320, -115992667603219680⟩,
   ⟨2, 5, 4, 251317446473642640, 309313780275252480, -38664222534406560, 77328445068813120⟩,
   ⟨2, 7, 6, 483302781680082000, 398724794886067650, -173989001404829520, -38664222534406560⟩,
   ⟨3, 5, 4, 502634892947285280, 193321112672032800, -234259701237875040, 154656890137626240⟩,
   ⟨3, 7, 6, 660988227615456000, 296730552159731040, -425306447878472160, -38664222534406560⟩,
   ⟨4, 5, 4, 1043934008428977120, 135324778870422960, -367310114076862320, 222319279572837720⟩,
   ⟨4, 7, 6, 1101930342230586960, 618627560550504960, -1312721859878330837, 452701822980619014⟩,
   ⟨6, 5, 5, 463970670412878720, 154656890137626240, -135324778870422960, 177211019949363400⟩]
def cert8_93 : List Row :=
  [⟨0, 1, 0, 23522142688998408000, -7056642806699522400, 13721249901915738000, -3550101165098833800⟩,
   ⟨0, 7, 6, 8232749941149442800, 4247053541069157000, -5488499960766295200, -1176107134449920400⟩,
   ⟨2, 1, 1, 23289943543763473360, 20777892708615260400, -6664607095216215600, -691529619299650005⟩,
   ⟨4, 1, 1, 41535635247451812960, -9408857075599363200, 27834535515314782800, -2436869173399348320⟩,
   ⟨6, 1, 1, 28226571226798089600, 1960178557416534000, 5428186774384248000, -784071422966613600⟩,
   ⟨2, 5, 4, 9800892787082670000, 10976999921532590400, -1920974986268203320, 2352214268899840800⟩,
   ⟨2, 7, 6, 79787325953184533040, 53362172442658609005, -39987642571297293600, -20385856997131953600⟩,
   ⟨3, 5, 4, 21169928420098567200, 8232749941149442800, -9777831862877769600, 6664607095216215600⟩,
   ⟨3, 7, 6, 56252365192441916240, 24582540158186450805, -36502611164826621745, -2352214268899840800⟩,
   ⟨4, 5, 4, 25482321246414942000, 5488499960766295200, -11369035633015897200, 6027549064055842050⟩,
   ⟨4, 7, 6, 47828356800963429600, 28618606938281396400, -50563865016822207167, 16009116323883822354⟩,
   ⟨6, 5, 5, 35283214033497612000, 8624785652632749600, -3136285691866454400, 6991303521452304600⟩]
def cert8_94 : List Row :=
  [⟨1, 0, 0, 9707667518858400, -2876345931513600, 5632844115880800, -1464805798456000⟩,
   ⟨2, 0, 0, 4674062138709600, 2277107195781600, -3475584667245600, -2428493823756000⟩,
   ⟨3, 0, 0, 39684043793066400, 17884027376888400, -24808483659304800, -4194671150124000⟩,
   ⟨6, 0, 0, 23969549429280000, 111857897336640, 7071017081637600, -3595432414392000⟩,
   ⟨1, 7, 6, 21213051244912800, 17310159242070420, -5872539610173600, -2566777533704460⟩,
   ⟨2, 5, 4, 14022186416128800, 19937194018413250, -1554529536610730, 5512996368734400⟩,
   ⟨2, 7, 6, 9707667518858400, 6928697881901250, -4434366644416800, -2037411701488800⟩,
   ⟨3, 5, 4, 40812634144507680, 15220663887592800, -17966222036642880, 15460359381885600⟩,
   ⟨3, 7, 6, 11385535978908000, 5147145351129600, -7310712575930400, -719086482878400⟩,
   ⟨4, 5, 4, 59917303606338360, -2277107195781600, -5632844115880800, 8897873979762495⟩,
   ⟨4, 7, 6, 18935944049131200, 10666449496029600, -22435090167738742, 7708787505801204⟩,
   ⟨6, 5, 5, 7909951311662400, 2636650437220800, -2277107195781600, 2996193678660000⟩]
def cert8_95 : List Row :=
  [⟨0, 7, 6, 526454602364242980, 292947745036503810, -409190069680416000, -66493386323067600⟩,
   ⟨1, 7, 6, 589361121333726615, 470568580132478400, -184135531356187200, -60753849912688635⟩,
   ⟨2, 5, 4, 102297517420104000, 122757020904124800, -15856115200116120, 30689255226031200⟩,
   ⟨2, 7, 6, 1024189207154581500, 728265435051767085, -456886614481770860, -235284290066239200⟩,
   ⟨3, 5, 4, 421361100487276875, 163676027872166400, -171364718582126100, 189250407227192400⟩,
   ⟨3, 7, 6, 342696683357348400, 154523092102999200, -219939662453223600, -20459503484020800⟩,
   ⟨4, 5, 4, 255743793550260000, 56263634581057200, -112527269162114400, 60099791484311100⟩,
   ⟨4, 7, 6, 598440476907608400, 352926435099358800, -639567824589993623, 205478096073136626⟩,
   ⟨6, 5, 5, 301777676389306800, 71608262194072800, -30689255226031200, 62657229419813700⟩]
def cert8_96 : List Row :=
  [⟨6, 0, 0, 21761196038400, -413896548790, 7803457902803, -4719546786524⟩,
   ⟨6, 1, 1, 43753651002880, 2272253401600, 8537343162880, -349577446400⟩,
   ⟨5, 2, 2, 873943616000, 1048732339200, -135461260480, 262183084800⟩,
   ⟨5, 3, 3, 7000960628480, 2971408294400, -3348192673280, 1747887232000⟩,
   ⟨6, 3, 3, 4544506803200, 1921974907585, -1808917560080, 2272253401600⟩,
   ⟨5, 4, 4, 11723281344320, -349577446400, -1136126700800, 1749441843240⟩,
   ⟨6, 4, 4, 4806689888000, 365963889200, 524366169600, 436971808000⟩]
def cert8_97 : List Row :=
  [⟨0, 1, 0, 123180303768500160, -37293119489545920, 71195955389133120, -18332644597554560⟩,
   ⟨0, 2, 1, 58764915559284480, 29382457779642240, -41813497609490880, -28847149844385600⟩,
   ⟨0, 3, 2, 361630249595596800, 174138994783225308, -288174105146491200, -172417089649621096⟩,
   ⟨0, 7, 6, 273399508627408800, 152088570782414220, -213527710118072440, -33902835899587200⟩,
   ⟨6, 1, 1, 479875189711829184, 21471796069738560, 97266224383663104, -5650472649931200⟩,
   ⟨5, 2, 2, 142391910778266240, 169172770526157060, -15074984907459828, 49724159319394560⟩,
   ⟨5, 3, 3, 111879358468637760, 45203781199449600, -53114442909353280, 30512552309628480⟩,
   ⟨6, 3, 3, 201156826337550720, 83626995218981760, -77910046420227840, 103968696758734080⟩,
   ⟨5, 4, 4, 565488650274708888, -16951417949793600, -54244537439339520, 84247215644173491⟩,
   ⟨6, 4, 4, 246360607537000320, 19070345193517800, 25992174189683520, 20341701539752320⟩]
def cert8_98 : List Row :=
  [⟨1, 0, 0, 1841296429396800, -1016853879734472, 1675759990999200, -341815603636384⟩,
   ⟨6, 0, 0, 188777944075200, 885390692480, 55495023760800, -27984670101600⟩,
   ⟨1, 2, 1, 1430550398289600, 1408664260842400, -440165658547200, -9572183130350⟩,
   ⟨1, 4, 3, 4742948279798400, -831476723527200, 1711864453871830, 133716670024980⟩,
   ⟨1, 7, 6, 102926668000800, 82056744535200, -30830568756000, -11690505256800⟩,
   ⟨5, 2, 2, 1102785728580000, 1119861120506400, -252122904957720, 202533120904800⟩,
   ⟨5, 3, 3, 69724517032800, 27984670101600, -33174250000800, 18972657696000⟩,
   ⟨6, 3, 3, 124745224351200, 51700492221600, -48157069387200, 64507036166400⟩,
   ⟨5, 4, 4, 3549302433472200, 51700492221600, -244272967836000, 504731046143025⟩,
   ⟨6, 4, 4, 153204210895200, 11650397616450, 16601075484000, 12806543944800⟩]
def cert8_99 : List Row :=
  [⟨0, 2, 1, 177680441222856, 73795976479368, -127638534425688, -99800431710408⟩,
   ⟨0, 3, 2, 316454073580359, 154361700565986, -265322792929158, -181098467339659⟩,
   ⟨0, 7, 6, 152016677312643, 91998217052456, -88277372050725, -44340930073440⟩,
   ⟨1, 2, 1, 124471325134728, 121937557701960, -38006511491520, -870982555014⟩,
   ⟨1, 4, 3, 23120627824008, -950162787288, 6967860440112, 433407587184⟩,
   ⟨1, 7, 6, 20903581320336, 16469488312992, -6334418581920, -2421983575440⟩,
   ⟨5, 2, 2, 111702454929351, 113702813545464, -25523536323285, 20586860391240⟩,
   ⟨5, 3, 3, 13935720880224, 5700976723728, -6595247582352, 3800651149152⟩,
   ⟨6, 3, 3, 25020953398584, 10451790660168, -9725195587536, 12985558092936⟩,
   ⟨5, 4, 4, 11718674376552, 1900325574576, -1583604645480, 1860735458439⟩,
   ⟨6, 4, 4, 31038651051408, 2454587200494, 3167209290960, 2533767432768⟩]
def cert8_100 : List Row :=
  [⟨2, 0, 0, 706989127876174000, 365684031660090000, -511957644324126000, -342588198081558000⟩,
   ⟨6, 0, 0, 3656840316600900000, 9025801650279202, 1080416183085254855, -536336579768132000⟩,
   ⟨2, 1, 1, 4528968013468984800, 3958814123802513920, -1389599320308342000, -246249771112362685⟩,
   ⟨6, 1, 1, 12190984066259936080, 1048294224092258000, 2413864534554348480, -755746998764186000⟩,
   ⟨2, 3, 2, 2267240996292558000, 1023915288648252000, -2006789657418048684, -1458702008776154083⟩,
   ⟨2, 7, 6, 1243325707644306000, 1007154770530497875, -463199773436114000, -121894677220030000⟩,
   ⟨5, 3, 3, 2681493994000570320, 1121431030424276000, -1271873463573661520, 706989127876174000⟩,
   ⟨6, 3, 3, 2413514608956594000, 999536353204246000, -932135766976700000, 1243325707644306000⟩,
   ⟨5, 4, 4, 4022524348260990000, -24378935444006000, -390062967104096000, 600331285308647750⟩,
   ⟨6, 4, 4, 2974230124168732000, 228552519787556250, 316926160772078000, 243789354440060000⟩]
def cert8_101 : List Row :=
  [⟨0, 1, 0, 184720538691793104, -54958176800864064, 106863121557235680, -27733524404139736⟩,
   ⟨0, 3, 2, 309903052515983472, 147374972052922995, -237052660640472026, -126709129846436592⟩,
   ⟨0, 7, 6, 215252859136717584, 126454693842728888, -131288977913175264, -54958176800864064⟩,
   ⟨2, 1, 1, 577757933312859936, 516681183449691520, -167927762447084640, -18722901725177468⟩,
   ⟨6, 1, 1, 764436360353737344, 83963881223542320, 120041030029463424, -15266160222462240⟩,
   ⟨2, 3, 2, 280897348093305216, 128235745868682816, -249327668822996232, -182060309870103490⟩,
   ⟨2, 7, 6, 166648027828263072, 135177002457148743, -62591256912095184, -15266160222462240⟩,
   ⟨5, 3, 3, 167927762447084640, 67171104978833856, -79922838811714080, 45798480667386720⟩,
   ⟨6, 3, 3, 300743356382506128, 123655897801944144, -115124808265862304, 155714834269114848⟩,
   ⟨5, 4, 4, 693083674099785696, -15266160222462240, -67171104978833856, 103428235507181676⟩,
   ⟨6, 4, 4, 367914461361339984, 28051569408774366, 39692016578401824, 30532320444924480⟩]
def cert8_102 : List Row :=
  [⟨1, 0, 0, 296753443986854400, -164911316989622136, 271863495330093720, -55356980704379692⟩,
   ⟨2, 0, 0, 3712855879353600, 1856427939676800, -2612750433619200, -1805765188886400⟩,
   ⟨6, 0, 0, 19183088709993600, 77924135739520, 5638040409388800, -2819020204694400⟩,
   ⟨1, 4, 3, 687257551324178400, -70062965575209600, 218920983701145600, 17960055933806400⟩,
   ⟨1, 7, 6, 10451001734476800, 8319547433366400, -3162803156486400, -1168862036092800⟩,
   ⟨2, 3, 2, 11826133541644800, 5431770638313600, -10516139556921600, -7700738120140800⟩,
   ⟨2, 7, 6, 57519448220896800, 47876623401072840, -19416093681655840, -5294257457596800⟩,
   ⟨5, 3, 3, 7013172216556800, 2819020204694400, -3215381725584000, 2200210891468800⟩,
   ⟨6, 3, 3, 12651212625945600, 5225500867238400, -4853406378240000, 6600632674406400⟩,
   ⟨5, 4, 4, 507220611964023000, 104166234392976000, -71850636924528000, 81365235726634875⟩,
   ⟨6, 4, 4, 15538989420998400, 1198943044374600, 1650158168601600, 1306375216809600⟩]
def cert8_103 : List Row :=
  [⟨0, 3, 2, 514544094875384, 244451181286312, -394882677462504, -215390551343184⟩,
   ⟨0, 7, 6, 3795654475708648, 2026464344948751, -2333527710430198, -729934646218568⟩,
   ⟨1, 4, 3, 1447903150695848, -526510236616672, 1376106300248120, -171304765980544⟩,
   ⟨1, 7, 6, 2046210237760248, 1708893570562928, -514544094875384, -266565748378640⟩,
   ⟨2, 3, 2, 466679527910232, 215390551343184, -411887194673808, -299153543532200⟩,
   ⟨2, 7, 6, 4364344651384872, 2815498243414093, -2307731995557304, -1196614174128800⟩,
   ⟨5, 3, 3, 275221260049624, 107695275671592, -128108105700848, 83762992189016⟩,
   ⟨6, 3, 3, 502577953134096, 203424409601896, -188642705097952, 263255118308336⟩,
   ⟨5, 4, 4, 5981024404597984, 1076952756715920, -574374803581824, 891221751470204⟩,
   ⟨6, 4, 4, 610273228805688, 49360334682813, 59830708706440, 47864566965152⟩]
def cert8_104 : List Row :=
  [⟨3, 0, 0, 10864778762008080, 4961802458941380, -6934965167239200, -1271410280660520⟩,
   ⟨6, 0, 0, 13985513087265720, 23116550557464, 4160979100343520, -2080489550171760⟩,
   ⟨6, 1, 1, 57815875571060880, 3929813594768880, 10692612798658560, -693496516723920⟩,
   ⟨3, 2, 2, 8668706459049000, 3929813594768880, -7725794528415600, -5663554886578680⟩,
   ⟨5, 2, 2, 16643916401374080, 19562606526607410, -1641320213050644, 5894720392153320⟩,
   ⟨3, 4, 3, 52148116205192280, 20854365540187850, -29921966959414160, 10633613256433440⟩,
   ⟨3, 7, 6, 34446045564064680, 15965832722261314, -22122936388019122, -3120734325257640⟩,
   ⟨5, 4, 4, 14447844098415000, 577913763936600, -1271410280660520, 2123833082467005⟩,
   ⟨6, 4, 4, 11327109773157360, 837974957708070, 1271410280660520, 924662022298560⟩]
def cert8_105 : List Row :=
  [⟨0, 1, 0, 2823521532375960, -852010006260816, 1634670360849240, -421601850643272⟩,
   ⟨0, 2, 1, 1347364661063616, 673682330531808, -960988030317432, -662732385530904⟩,
   ⟨0, 7, 6, 4953546548028000, 2760776609434272, -3843952121269728, -634053958147584⟩,
   ⟨6, 1, 1, 19696746075946056, 386376630746184, 4317539799393648, -128792210248728⟩,
   ⟨3, 2, 2, 4299678403688304, 1961604433019088, -3827266490792160, -2803707346183848⟩,
   ⟨5, 2, 2, 10828452753989208, 12649692445962798, -1062698001666666, 3824137935077616⟩,
   ⟨3, 4, 3, 29719141241144472, 11874912796645936, -17024342009215081, 6073048067882328⟩,
   ⟨3, 7, 6, 17493958156890384, 8069935797712790, -11274014543679854, -1575227802272904⟩,
   ⟨5, 4, 4, 11878604622171144, 376469537650128, -941173844125320, 1720119038802723⟩,
   ⟨6, 4, 4, 5647043064751920, 433435322952450, 604332678859416, 475540468610688⟩]
def cert8_106 : List Row :=
  [⟨1, 0, 0, 863439114222770400, -475438087122269093, 784723855107187000, -160294780070534946⟩,
   ⟨3, 0, 0, 72977858069356800, 33429298339224000, -46801017674913600, -8725613464814400⟩,
   ⟨6, 0, 0, 93998654143682400, 290853782160480, 27763315569864000, -13881657784932000⟩,
   ⟨1, 2, 1, 177288600853274400, 172925794120867200, -53940155964307200, -1412954453109150⟩,
   ⟨1, 4, 3, 1189900617882278400, -248283364953355200, 452542043788783200, 34614864886593600⟩,
   ⟨1, 7, 6, 300147932831695200, 249869840128776000, -75357570832488000, -39614479107688800⟩,
   ⟨3, 2, 2, 307448433139881600, 136381787954312825, -271705042974544250, -196722921752179200⟩,
   ⟨5, 2, 2, 13485038991076800, 15864751754208000, -1725291753270120, 4362806732407200⟩,
   ⟨3, 4, 3, 72184620481646400, 28556553157574400, -40455116973230400, 15468132960352800⟩,
   ⟨3, 7, 6, 44817923705637600, 20081435773089600, -28953171951429600, -2776331556986400⟩,
   ⟨5, 4, 4, 28953171951429600, 4759425526262400, -3966187938552000, 4610693478566700⟩,
   ⟨6, 4, 4, 76547427214053600, 5800549860132300, 8328994670959200, 6345900701683200⟩]
def cert8_107 : List Row :=
  [⟨0, 2, 1, 562850096608800, 294826241080800, -402035783292000, -266613203656800⟩,
   ⟨0, 7, 6, 5892193651196736, 2778273348394752, -3805938748497600, -616454867714400⟩,
   ⟨1, 2, 1, 26793506891155680, 26433230282408119, -8265096076781765, -174634855923322⟩,
   ⟨1, 4, 3, 1152502578770400, -80407156658400, 375233397739200, 19749126196800⟩,
   ⟨1, 7, 6, 8310496236483168, 6922385663846442, -2117388458671200, -1071113537466918⟩,
   ⟨3, 2, 2, 9756068341219200, 4315184074000800, -8624725540516800, -6244955833802400⟩,
   ⟨5, 2, 2, 13454797547505600, 15679395548388000, -1294555222200240, 4770824628398400⟩,
   ⟨3, 4, 3, 1474131205404000, 574911170107560, -804071566584000, 321628626633600⟩,
   ⟨3, 7, 6, 1420526434298400, 639025297653600, -911281108795200, -80407156658400⟩,
   ⟨5, 4, 4, 2305005157540800, 134011927764000, -214419084422400, 341730415798200⟩,
   ⟨6, 4, 4, 2385412314199200, 175890655190250, 268023855528000, 187616698869600⟩]
def cert8_108 : List Row :=
  [⟨2, 0, 0, 33592085788800, 15899043505755, -27223090917160, -19120901031665⟩,
   ⟨3, 0, 0, 53747337262080, 24894135004200, -35271690078240, -7558219302480⟩,
   ⟨6, 0, 0, 70543380156480, -111973619296, 20995053618000, -10077625736640⟩,
   ⟨2, 1, 1, 27713470775760, 25194064341600, -8398021447200, -997265046855⟩,
   ⟨6, 1, 1, 169373272552176, -2519406434160, 53233575950016, -22674657907440⟩,
   ⟨2, 7, 6, 24354262196880, 19577887498785, -9237823591920, -2519406434160⟩,
   ⟨3, 4, 3, 35271690078240, 13772755173408, -19315449328560, 7558219302480⟩,
   ⟨3, 7, 6, 48981525090960, 22255393146392, -31055985789416, -2519406434160⟩,
   ⟨5, 4, 4, 84052494656592, 18475647183840, -15956240749680, 14495622019494⟩,
   ⟨6, 4, 4, 57106545840960, 4513936527870, 5878615013040, 5038812868320⟩]
def cert8_109 : List Row :=
  [⟨0, 1, 0, 161788752881280, -46225357966080, 92450715932160, -24396716704320⟩,
   ⟨0, 7, 6, 98228885677920, 50398480560240, -69338036949120, -11556339491520⟩,
   ⟨2, 1, 1, 179123262118560, 161788752881280, -52003527711840, -5055898527540⟩,
   ⟨6, 1, 1, 646977388939600, 17334509237280, 139079558666640, -5778169745760⟩,
   ⟨2, 7, 6, 883298420836688, 579117344571190, -459145345807984, -231126789830400⟩,
   ⟨3, 4, 3, 196457771355840, 77427474593184, -109785225169440, 40447188220320⟩,
   ⟨3, 7, 6, 684621466253632, 314814704892199, -440504826207531, -57781697457600⟩,
   ⟨5, 4, 4, 1157344050375272, 208014110847360, -115563394915200, 173558855025709⟩,
   ⟨6, 4, 4, 317799336016800, 24196085810370, 34669018474560, 28890848728800⟩]
def cert8_110 : List Row :=
  [⟨1, 0, 0, 30400538175383040, -9178906453920000, 17623500391526400, -4544578573185280⟩,
   ⟨2, 0, 0, 358711664219193600, 235922955186160504, -228068707104613097, -115700864649004153⟩,
   ⟨3, 0, 0, 734344455343435776, 327934597698628011, -451951226207887882, -70273707811211520⟩,
   ⟨6, 0, 0, 74826445412355840, 386737925258496, 21955944237776640, -11088118996335360⟩,
   ⟨1, 4, 3, 185267047865921280, -67703614004113920, 177263041438103040, -22222615625280000⟩,
   ⟨1, 7, 6, 182329797800666880, 151635534618758400, -46555413534282240, -23549834346716160⟩,
   ⟨2, 7, 6, 312404491090911744, 201818772799777728, -165000022415665920, -85253683144008960⟩,
   ⟨3, 4, 3, 37376507080362240, 14609147512059072, -20487319205149440, 8077437679449600⟩,
   ⟨3, 7, 6, 35761019544472320, 16127821739877120, -22910550508984320, -2056075045678080⟩,
   ⟨5, 4, 4, 405970912735738560, -21588787979619840, -37303075828730880, 60072133049150040⟩,
   ⟨6, 4, 4, 60727645099134720, 4639937212456560, 6535381395191040, 5066756362563840⟩]
def cert8_111 : List Row :=
  [⟨0, 7, 6, 534035144383066304, 322102001311513433, -310416676959316210, -154378174161895600⟩,
   ⟨1, 4, 3, 158788979137949760, -42551295063110720, 118832275237223840, -11853184889210560⟩,
   ⟨1, 7, 6, 540098941737091152, 448864271092570400, -136475495141440480, -71019197994725008⟩,
   ⟨2, 7, 6, 779584546715410720, 504103522651252043, -411089090927415968, -212497016199315120⟩,
   ⟨3, 4, 3, 94702577427045200, 37011842931419172, -51891823247696000, 20497270182839920⟩,
   ⟨3, 7, 6, 90551231567229520, 40735081249441360, -58118842037419520, -5189182324769600⟩,
   ⟨5, 4, 4, 556539812159298560, 89513395102275600, -53708037061365360, 82994485785253660⟩,
   ⟨6, 4, 4, 153859255929418640, 11724308815026315, 16605383439262720, 12713496695685520⟩]
def cert8_112 : List Row :=
  [⟨6, 0, 0, 200791907097600, -3608703771290, 71358890635989, -42814773880212⟩,
   ⟨4, 1, 1, 44450116838400, -11495719872000, 32188015641600, -3065525299200⟩,
   ⟨6, 1, 1, 383392341696000, 29888871667200, 67959717235200, -4598287948800⟩,
   ⟨5, 2, 2, 8430194572800, 9962957222400, -1494443583360, 2299143974400⟩,
   ⟨4, 3, 3, 28356109017600, 10997572010880, -15327626496000, 6131050598400⟩,
   ⟨5, 3, 3, 42406433305600, 17626770470400, -20331645734400, 10729338547200⟩,
   ⟨6, 3, 3, 76221328601600, 31234289934455, -29708593046640, 36786303590400⟩,
   ⟨4, 7, 6, 47515642137600, 28356109017600, -50581167436800, 16094007820800⟩]
def cert8_113 : List Row :=
  [⟨0, 1, 0, 70303828228452000, -22095488871799200, 40173616130544000, -10154997410776400⟩,
   ⟨0, 2, 1, 34147573710962400, 16069446452217600, -26112850484853600, -18606727470988800⟩,
   ⟨0, 3, 2, 400404068595004500, 179967759701412375, -248851712846266750, -40173616130544000⟩,
   ⟨0, 7, 6, 184440215010788100, 110122752047368450, -110477444358996000, -50217020163180000⟩,
   ⟨4, 1, 1, 136590294843849600, -34147573710962400, 98425359519832800, -9514803820392000⟩,
   ⟨6, 1, 1, 198859399846192800, 20086808065272000, 32602434629018400, -4017361613054400⟩,
   ⟨5, 2, 2, 131532175904512500, 154484981005912125, -13313755759465605, 46199658550125600⟩,
   ⟨4, 3, 3, 86373274680669600, 34047139670636040, -48208339356652800, 18078127258744800⟩,
   ⟨5, 3, 3, 64277785808870400, 26112850484853600, -30248369792409600, 18078127258744800⟩,
   ⟨6, 3, 3, 114494805972050400, 48208339356652800, -44663608521604800, 60260424195816000⟩,
   ⟨4, 7, 6, 138598975650376800, 78338551454560800, -157934374446985643, 53424035773806666⟩]
def cert8_114 : List Row :=
  [⟨1, 0, 0, 122609319300, -35420470020, 70840940040, -18618452190⟩,
   ⟨6, 0, 0, 299711669400, 1816434360, 87188849280, -43594424640⟩,
   ⟨1, 2, 1, 27248094391960, 26421514463552, -8107743465592, -137146686482⟩,
   ⟨1, 7, 6, 163479092400, 130783273920, -49043727720, -18271192680⟩,
   ⟨5, 2, 2, 17115655496160, 17345131703640, -3925829308362, 3122450664840⟩,
   ⟨4, 3, 3, 8126946960860, 3032410282989, -4045026808605, 1953575154180⟩,
   ⟨5, 3, 3, 108986061600, 43594424640, -50646463920, 32695818480⟩,
   ⟨6, 3, 3, 198899562420, 81739546200, -75969695880, 103536758520⟩,
   ⟨4, 7, 6, 6822527456160, 3795439595220, -8430071864760, 2955827743740⟩]
def cert8_115 : List Row :=
  [⟨0, 2, 1, 11246717083714560, 4711462562096640, -8131072486199040, -6315279614219520⟩,
   ⟨0, 3, 2, 30386852465200560, 14839330037760360, -25457096101651200, -17250032283805440⟩,
   ⟨0, 7, 6, 23747037351755760, 14397205235929088, -13862142001927056, -6915211179851520⟩,
   ⟨1, 2, 1, 37995665823360000, 37450108896882832, -11702665073594880, -248180071789601⟩,
   ⟨1, 7, 6, 3647583919042560, 2887670602575360, -1139869974700800, -388896814897920⟩,
   ⟨5, 2, 2, 33042488467327920, 33638864602058635, -7560929408726591, 6079306531737600⟩,
   ⟨4, 3, 3, 3343618592455680, 1307050904323584, -1823791959521280, 759913316467200⟩,
   ⟨5, 3, 3, 2431722612695040, 987887311407360, -1113049504707840, 759913316467200⟩,
   ⟨6, 3, 3, 4407497235509760, 1823791959521280, -1698629766220800, 2279739949401600⟩,
   ⟨4, 7, 6, 15654214319224320, 8739003139372800, -18997832911680000, 6611245853264640⟩]
def cert8_116 : List Row :=
  [⟨2, 0, 0, 1146380134727916800, 573190067363958400, -859785101045937600, -588274016505115200⟩,
   ⟨6, 0, 0, 6090144465742058000, 42989255052296880, 1791218960512370000, -931433859466432400⟩,
   ⟨2, 1, 1, 3725735437865729600, 3224539272491105040, -1146380134727916800, -219273322351398245⟩,
   ⟨4, 1, 1, 2865950336819792000, -358243792102474000, 1289677651568906400, -30167898282313600⟩,
   ⟨6, 1, 1, 14385511915311547960, 1146380134727916800, 2978024055681843560, -1003082617886927200⟩,
   ⟨2, 3, 2, 3792339370779526280, 1719570202091875200, -3353523512588073200, -2436057786296823200⟩,
   ⟨2, 7, 6, 5104749200243710160, 4196811037307968595, -1791218960512370000, -501541308943463600⟩,
   ⟨4, 3, 3, 5063088782947295900, 2013316589800753385, -2865950336819792000, 1074731376307422000⟩,
   ⟨5, 3, 3, 2221111511035338800, 859785101045937600, -1019941149279984800, 716487584204948000⟩,
   ⟨6, 3, 3, 4012330471547708800, 1647921443671380400, -1534126356768241600, 2077813994194349200⟩,
   ⟨4, 7, 6, 4800466814173151600, 2722652819978802400, -5519683617024508567, 1869638801263553154⟩]
def cert8_117 : List Row :=
  [⟨0, 1, 0, 152366037507618480, -46556289238438980, 88880188546110780, -22807879071356470⟩,
   ⟨0, 3, 2, 277221540465250290, 126854019665112888, -187688031303428138, -63485848961507700⟩,
   ⟨0, 7, 6, 184108961988372330, 107690810460631580, -112158333165330270, -46556289238438980⟩,
   ⟨2, 1, 1, 424181489825497950, 367336888124097666, -131204087853782580, -25427462169186483⟩,
   ⟨4, 1, 1, 253943395846030800, -57137264065356930, 169295597230687200, -14701986075296520⟩,
   ⟨6, 1, 1, 349046503055121690, 33859119446137440, 59061674902671630, -8464779861534360⟩,
   ⟨2, 3, 2, 230665251226811310, 105809748269179500, -205159532959819620, -150249842542234890⟩,
   ⟨2, 7, 6, 307314333097816590, 249677149235938515, -118506918061481040, -23278144619219490⟩,
   ⟨4, 3, 3, 186225156953755920, 72585487312657137, -101577358338412320, 40207704342288210⟩,
   ⟨5, 3, 3, 137552672749933350, 55021069099973340, -63485848961507700, 42323899307671800⟩,
   ⟨6, 3, 3, 247594810949880030, 101577358338412320, -94357399044750660, 129087892888398990⟩,
   ⟨4, 7, 6, 296267295153702600, 167179402265303610, -339884432290064389, 115359759812890068⟩]
def cert8_118 : List Row :=
  [⟨1, 0, 0, 24418166456947200, -12707413156166400, 21241313167905600, -4433059981767200⟩,
   ⟨2, 0, 0, 85769051281804800, 56503708580247201, -54567127082361600, -27610748986237515⟩,
   ⟨6, 0, 0, 9405977385201600, 53985742166720, 2740814602310400, -1370407301155200⟩,
   ⟨1, 7, 6, 5107881758851200, 4111221903465600, -1557281024040000, -538636024785600⟩,
   ⟨2, 3, 2, 5793085409428800, 2678523361348800, -5166894513446400, -3799765698657600⟩,
   ⟨2, 7, 6, 94061874737040000, 76826798308791300, -36876414649267200, -5419337963659200⟩,
   ⟨4, 3, 3, 186886485761320800, 70276181544570132, -96731519863902030, 35506007348112000⟩,
   ⟨5, 3, 3, 3488309493849600, 1370407301155200, -1674535124673600, 934368614424000⟩,
   ⟨6, 3, 3, 13766364252513600, 5793085409428800, -5342389960118400, 7350366433468800⟩,
   ⟨4, 7, 6, 112435689935688000, 62540405925446400, -138590710153104253, 48559840094390886⟩]
def cert8_119 : List Row :=
  [⟨0, 3, 2, 14665619491646540, 6917745043229500, -11068392069167200, -5810905836312780⟩,
   ⟨0, 7, 6, 53119920621650012, 31974890349241214, -30991497793668160, -15219039095104900⟩,
   ⟨1, 7, 6, 87666508314837656, 73051387656503520, -21860074336605220, -11648303106381764⟩,
   ⟨2, 3, 2, 13282070483000640, 6087615638041960, -11767448410377760, -8578003853604580⟩,
   ⟨2, 7, 6, 138657214098348860, 111703040652851794, -55577013243394284, -9961552862250480⟩,
   ⟨4, 3, 3, 52335049436660180, 19721107909680849, -27117560569459640, 10238262663979660⟩,
   ⟨5, 3, 3, 7747874448417040, 3043807819020980, -3662335611121500, 2213678413833440⟩,
   ⟨6, 3, 3, 14112199888188180, 5810905836312780, -5436533751620360, 7194454844958680⟩,
   ⟨4, 7, 6, 41506470259377000, 22413493940063580, -49175575832254908, 17268650427122196⟩]
def cert8_120 : List Row :=
  [⟨3, 0, 0, 1206509439002400, 566799038610480, -911392022268000, -491283699622560⟩,
   ⟨6, 0, 0, 68981745201379920, 1573696062641132, 18418779426672866, -9315389663612168⟩,
   ⟨4, 1, 1, 4243614854160240, -1588426095952800, 4094320160988720, -511841414410560⟩,
   ⟨6, 1, 1, 86799814639733520, -3343506733120320, 28936595576070000, -11763033034072320⟩,
   ⟨3, 2, 2, 1090198457112960, 498227638839840, -970324137993600, -710885777369040⟩,
   ⟨5, 2, 2, 249981811822080, 301193363549520, -32723313561432, 81591285803040⟩,
   ⟨3, 7, 6, 9430996344672240, 4370893110462767, -6073679718145571, -888824219811840⟩,
   ⟨4, 7, 6, 2239420397572800, 1339312276532880, -2385243121135680, 758024441670960⟩]
def cert8_121 : List Row :=
  [⟨0, 1, 0, 229718944087626, -45866810284260, 105532485163980, -31884118265027⟩,
   ⟨0, 2, 1, 918852312000, 459426156000, -650088010740, -448907715060⟩,
   ⟨0, 7, 6, 686842103220, 371369476100, -466317548340, -112559408220⟩,
   ⟨4, 1, 1, 165126948989520, -67334283761560, 166717513290623, -21090212985182⟩,
   ⟨6, 1, 1, 2310913564680, 169987677720, 443346240540, -75805315740⟩,
   ⟨3, 2, 2, 10948735998102, 5306372101800, -9257516661540, -6418183399320⟩,
   ⟨5, 2, 2, 1346118637080, 1823921839320, -158272310742, 500774510040⟩,
   ⟨3, 7, 6, 2255782425960, 1016057214480, -1447192391400, -130936454460⟩,
   ⟨4, 7, 6, 66793985444508, 39147702752760, -67696843801216, 21325887268308⟩]
def cert8_122 : List Row :=
  [⟨1, 0, 0, 97706699956101600, -29480469814341000, 56434042216024200, -14553057321047700⟩,
   ⟨3, 0, 0, 2722536747633830400, 1215694450603690200, -1675332984592121400, -260270433503753400⟩,
   ⟨6, 0, 0, 240897553340043600, 1010758965063120, 70753127554418400, -35376563777209200⟩,
   ⟨1, 2, 1, 8422499546138386800, 7563639991023708481, -2640750366769433555, -415735841828239828⟩,
   ⟨1, 7, 6, 1641187796957326800, 1374101262168748134, -404303586025248000, -218387257799899482⟩,
   ⟨3, 2, 2, 2376125867035884600, 1046977827977881800, -2099009450781079200, -1517823045869785200⟩,
   ⟨5, 2, 2, 3410469207950477400, 3974809630110719400, -323990363259607590, 1213753057213296600⟩,
   ⟨3, 7, 6, 115394981844706200, 51912225793373400, -74122324104628800, -6738393100420800⟩,
   ⟨4, 7, 6, 201309493875071400, 119606477532469200, -214786280075913000, 68614983589861800⟩]
def cert8_123 : List Row :=
  [⟨0, 2, 1, 31675546562400, 15837773281200, -22766799091725, -15681479465925⟩,
   ⟨0, 7, 6, 135193743594819, 64757714872383, -88097613876675, -14847912451125⟩,
   ⟨1, 2, 1, 989609743425420, 973681377376963, -304770575755685, -7192317091339⟩,
   ⟨1, 7, 6, 169685323504047, 139401150947736, -46523459013525, -20381992932186⟩,
   ⟨3, 2, 2, 245485485858600, 109874552138325, -217665186739650, -158377732812000⟩,
   ⟨5, 2, 2, 548382899861550, 621632601287100, -68498369441190, 174215506093200⟩,
   ⟨3, 7, 6, 77209144745850, 35009814621600, -49493041503750, -4949304150375⟩,
   ⟨4, 7, 6, 135610933720275, 80178727236075, -144519681190950, 46295029591200⟩]
def cert8_124 : List Row :=
  [⟨2, 0, 0, 89125244027164800, 46742506768929715, -63930729815296560, -42327769614673665⟩,
   ⟨3, 0, 0, 76107316365880800, 36147445249843200, -58315995656973600, -31629014593612800⟩,
   ⟨6, 0, 0, 111689957783695200, 856619145243680, 32617421299663200, -16802914002856800⟩,
   ⟨2, 1, 1, 44478301772268000, 40524674948066400, -12849287178655200, -1050182125178550⟩,
   ⟨4, 1, 1, 44478301772268000, -2965220118151200, 14826100590756000, 624256866979200⟩,
   ⟨6, 1, 1, 198146311878060000, 10872473766554400, 48539229519849600, -20756540827058400⟩,
   ⟨2, 7, 6, 46455115184368800, 37744781087299650, -16802914002856800, -4942033530252000⟩,
   ⟨3, 7, 6, 53678549190302400, 23974326603208800, -34594234711764000, -2965220118151200⟩,
   ⟨4, 7, 6, 88956603544536000, 49420335302520000, -103952749765601373, 35813186586580326⟩]
def cert8_125 : List Row :=
  [⟨0, 1, 0, 1599162228144, -468047481408, 936094962816, -244858173144⟩,
   ⟨0, 7, 6, 585059351760, 296863448856, -390039567840, -78007913568⟩,
   ⟨2, 1, 1, 1560158271360, 1443146401008, -468047481408, -41441704083⟩,
   ⟨4, 1, 1, 3744379851264, -1092110789952, 2964300715584, -312031654272⟩,
   ⟨6, 1, 1, 3159320499504, 78007913568, 753076396368, -156015827136⟩,
   ⟨2, 7, 6, 7795704768800, 5096800597057, -4056411505536, -2067209709552⟩,
   ⟨3, 7, 6, 5493209844720, 2523406336632, -3539449794408, -468047481408⟩,
   ⟨4, 7, 6, 4820844296528, 2873221972147, -5123847184659, 1630601349519⟩]
def cert8_126 : List Row :=
  [⟨1, 0, 0, 78240447202291200, -24450139750716000, 47270270184717600, -12043957729056400⟩,
   ⟨2, 0, 0, 777473035060104000, 510926322791568520, -495522832281177600, -251795454145282200⟩,
   ⟨3, 0, 0, 1627305308187388560, 726811145323730775, -1001943712173176610, -156480894404582400⟩,
   ⟨6, 0, 0, 185821062105441600, 217334575561920, 55420316768289600, -27710158384144800⟩,
   ⟨1, 7, 6, 286881639741734400, 236351350923588000, -74980428568862400, -36914916878532000⟩,
   ⟨2, 7, 6, 599961256014209040, 389188040463035055, -314591798125879200, -163000931671440000⟩,
   ⟨3, 7, 6, 89650512419292000, 40664442953822400, -57050326085004000, -4890027950143200⟩,
   ⟨4, 7, 6, 541163093149180800, 301551723592164000, -661980860697107282, 231176126105461884⟩]
def cert8_127 : List Row :=
  [⟨0, 7, 6, 2802325925097765, 1654782781845165, -1727437439945565, -714801699287820⟩,
   ⟨1, 7, 6, 4164737150913435, 3454874879891130, -1072202548931730, -535827994514235⟩,
   ⟨2, 7, 6, 5955090332045580, 4586693317553475, -2538425629878280, -714801699287820⟩,
   ⟨3, 7, 6, 841796394867180, 387207594881505, -536101274465865, -59566808273985⟩,
   ⟨4, 7, 6, 1727437439945565, 1012635740657745, -1783275779055142, 566454877768284⟩]

/-- The certificates of the masks 1 to 32. -/
def block8_0 : List (List Row) :=
  [cert8_1, cert8_2, cert8_3, cert8_4, cert8_5, cert8_6, cert8_7, cert8_8,
   cert8_9, cert8_10, cert8_11, cert8_12, cert8_13, cert8_14, cert8_15, cert8_16,
   cert8_17, cert8_18, cert8_19, cert8_20, cert8_21, cert8_22, cert8_23, cert8_24,
   cert8_25, cert8_26, cert8_27, cert8_28, cert8_29, cert8_30, cert8_31, cert8_32]

theorem check8_0 : splitsCheck planes8 8 1 block8_0 = true := by decide +kernel

/-- The certificates of the masks 33 to 64. -/
def block8_1 : List (List Row) :=
  [cert8_33, cert8_34, cert8_35, cert8_36, cert8_37, cert8_38, cert8_39, cert8_40,
   cert8_41, cert8_42, cert8_43, cert8_44, cert8_45, cert8_46, cert8_47, cert8_48,
   cert8_49, cert8_50, cert8_51, cert8_52, cert8_53, cert8_54, cert8_55, cert8_56,
   cert8_57, cert8_58, cert8_59, cert8_60, cert8_61, cert8_62, cert8_63, cert8_64]

theorem check8_1 : splitsCheck planes8 8 33 block8_1 = true := by decide +kernel

/-- The certificates of the masks 65 to 96. -/
def block8_2 : List (List Row) :=
  [cert8_65, cert8_66, cert8_67, cert8_68, cert8_69, cert8_70, cert8_71, cert8_72,
   cert8_73, cert8_74, cert8_75, cert8_76, cert8_77, cert8_78, cert8_79, cert8_80,
   cert8_81, cert8_82, cert8_83, cert8_84, cert8_85, cert8_86, cert8_87, cert8_88,
   cert8_89, cert8_90, cert8_91, cert8_92, cert8_93, cert8_94, cert8_95, cert8_96]

theorem check8_2 : splitsCheck planes8 8 65 block8_2 = true := by decide +kernel

/-- The certificates of the masks 97 to 127. -/
def block8_3 : List (List Row) :=
  [cert8_97, cert8_98, cert8_99, cert8_100, cert8_101, cert8_102, cert8_103, cert8_104,
   cert8_105, cert8_106, cert8_107, cert8_108, cert8_109, cert8_110, cert8_111, cert8_112,
   cert8_113, cert8_114, cert8_115, cert8_116, cert8_117, cert8_118, cert8_119, cert8_120,
   cert8_121, cert8_122, cert8_123, cert8_124, cert8_125, cert8_126, cert8_127]

theorem check8_3 : splitsCheck planes8 8 97 block8_3 = true := by decide +kernel

/-- The certificates of the masks 1, ..., 127. -/
def certs8 : List (List Row) :=
  block8_0 ++ (block8_1 ++ (block8_2 ++ (block8_3)))

theorem splits8 : splitsCheck planes8 8 1 certs8 = true :=
  splitsCheck_append (splitsCheck_append (splitsCheck_append (check8_3) _ _ check8_2 rfl) _ _ check8_1 rfl) _ _ check8_0 rfl

/-- **The eight polytopes form a lock.** -/
theorem lock8 : IsLock (bodies planes8 8) :=
  isLock_of_checks (n := 7) (I := inner8) (C := certs8) (by decide +kernel) (by decide +kernel) splits8

end GF96

#print axioms GF96.isLock_of_checks
#print axioms GF96.lock8
