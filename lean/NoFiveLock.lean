import Mathlib

/-!
# Five convex bodies never form a lock

Among five bodies some single body has no force balance: no weights on its contact normals that sum to
zero while the normals span 3-space.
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

/-! ## Five bodies: the affine setting

The labels 0, 1, 2, 3, 4 stand for the bodies A, B, C, D, E. -/

/-- Ten affine functions, one for each pair of five labels, with a positive relation at every label
and a point for every pair. `F X Y` is non-negative on the side of `X`; the point `p X Y` lies on the
plane of the pair and strictly inside the planes of `X` and of `Y` with the other three. -/
structure Setting (F : Fin 5 → Fin 5 → V →ᵃ[ℝ] ℝ) (c : Fin 5 → Fin 5 → ℝ) (p : Fin 5 → Fin 5 → V) :
    Prop where
  anti : ∀ X Y x, F Y X x = -F X Y x
  pos : ∀ X Y, X ≠ Y → 0 < c X Y
  one : ∀ X x, ∑ Y, c X Y * F X Y x = 1
  symm : ∀ X Y, p X Y = p Y X
  zero : ∀ X Y, X ≠ Y → F X Y (p X Y) = 0
  inner : ∀ X Y Z, X ≠ Y → X ≠ Z → Y ≠ Z → 0 < F X Z (p X Y)

/-- At the point of the pair `u, v` the other three labels are in the cyclic order `x, y, z`. -/
def Tri (F : Fin 5 → Fin 5 → V →ᵃ[ℝ] ℝ) (p : Fin 5 → Fin 5 → V) (u v x y z : Fin 5) : Prop :=
  0 < F x y (p u v) ∧ 0 < F y z (p u v) ∧ 0 < F z x (p u v)

theorem Setting.relabel {F : Fin 5 → Fin 5 → V →ᵃ[ℝ] ℝ} {c : Fin 5 → Fin 5 → ℝ}
    {p : Fin 5 → Fin 5 → V} (S : Setting F c p) (s : Fin 5 ≃ Fin 5) :
    Setting (fun X Y => F (s X) (s Y)) (fun X Y => c (s X) (s Y)) (fun X Y => p (s X) (s Y)) where
  anti := fun X Y x => S.anti _ _ x
  pos := fun X Y h => S.pos _ _ (s.injective.ne h)
  one := fun X x => by
    rw [← S.one (s X) x]
    exact Equiv.sum_comp s fun Y => c (s X) Y * F (s X) Y x
  symm := fun X Y => S.symm _ _
  zero := fun X Y h => S.zero _ _ (s.injective.ne h)
  inner := fun X Y Z h1 h2 h3 => S.inner _ _ _ (s.injective.ne h1) (s.injective.ne h2)
    (s.injective.ne h3)

/-- Signs at the point of a pair, for the labels 0, 1 and 2, 3, 4. -/
theorem Setting.signs0 {F : Fin 5 → Fin 5 → V →ᵃ[ℝ] ℝ} {c : Fin 5 → Fin 5 → ℝ}
    {p : Fin 5 → Fin 5 → V} (S : Setting F c p) : Tri F p 0 1 2 3 4 ∨ Tri F p 0 1 2 4 3 := by
  set q := p 0 1 with hq
  have hq' : p 1 0 = q := S.symm 1 0
  have i02 : 0 < F 0 2 q := S.inner 0 1 2 (by decide) (by decide) (by decide)
  have i03 : 0 < F 0 3 q := S.inner 0 1 3 (by decide) (by decide) (by decide)
  have i04 : 0 < F 0 4 q := S.inner 0 1 4 (by decide) (by decide) (by decide)
  have i12 : 0 < F 1 2 q := hq' ▸ S.inner 1 0 2 (by decide) (by decide) (by decide)
  have i13 : 0 < F 1 3 q := hq' ▸ S.inner 1 0 3 (by decide) (by decide) (by decide)
  have i14 : 0 < F 1 4 q := hq' ▸ S.inner 1 0 4 (by decide) (by decide) (by decide)
  have o2 := S.one 2 q
  have o3 := S.one 3 q
  have o4 := S.one 4 q
  have z2 : F 2 2 q = 0 := by linarith [S.anti 2 2 q]
  have z3 : F 3 3 q = 0 := by linarith [S.anti 3 3 q]
  have z4 : F 4 4 q = 0 := by linarith [S.anti 4 4 q]
  rw [Fin.sum_univ_five, S.anti 0 2, S.anti 1 2, z2, S.anti 4 2] at o2
  rw [Fin.sum_univ_five, S.anti 0 3, S.anti 1 3, z3, S.anti 2 3] at o3
  rw [Fin.sum_univ_five, S.anti 0 4, S.anti 1 4, z4, S.anti 3 4] at o4
  have c20 := mul_pos (S.pos 2 0 (by decide)) i02
  have c21 := mul_pos (S.pos 2 1 (by decide)) i12
  have c30 := mul_pos (S.pos 3 0 (by decide)) i03
  have c31 := mul_pos (S.pos 3 1 (by decide)) i13
  have c40 := mul_pos (S.pos 4 0 (by decide)) i04
  have c41 := mul_pos (S.pos 4 1 (by decide)) i14
  have e2 : 0 < c 2 3 * F 2 3 q - c 2 4 * F 4 2 q := by linarith
  have e3 : 0 < c 3 4 * F 3 4 q - c 3 2 * F 2 3 q := by linarith
  have e4 : 0 < c 4 2 * F 4 2 q - c 4 3 * F 3 4 q := by linarith
  have p23 := S.pos 2 3 (by decide)
  have p24 := S.pos 2 4 (by decide)
  have p34 := S.pos 3 4 (by decide)
  have p32 := S.pos 3 2 (by decide)
  have p42 := S.pos 4 2 (by decide)
  have p43 := S.pos 4 3 (by decide)
  rcases le_or_gt 0 (F 2 3 q) with h | h
  · left
    have h1 : 0 < F 3 4 q := (mul_pos_iff_of_pos_left p34).1 (by linarith [mul_nonneg p32.le h])
    have h2 : 0 < F 4 2 q := (mul_pos_iff_of_pos_left p42).1 (by linarith [mul_pos p43 h1])
    have h3 : 0 < F 2 3 q := (mul_pos_iff_of_pos_left p23).1 (by linarith [mul_pos p24 h2])
    exact ⟨h3, h1, h2⟩
  · right
    have h1 : F 4 2 q < 0 := by
      by_contra h0
      linarith [mul_nonneg p24.le (not_lt.1 h0), mul_neg_of_pos_of_neg p23 h]
    have h2 : F 3 4 q < 0 := by
      by_contra h0
      linarith [mul_nonneg p43.le (not_lt.1 h0), mul_neg_of_pos_of_neg p42 h1]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hq, S.anti 4 2]; linarith
    · rw [← hq, S.anti 3 4]; linarith
    · rw [← hq, S.anti 2 3]; linarith

/-- The permutation with given values. -/
noncomputable def permOf (f : Fin 5 → Fin 5) (h : Function.Injective f) : Fin 5 ≃ Fin 5 :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.1 h)

/-- Signs at the point of a pair: the other three labels are in cyclic order. -/
theorem Setting.signs {F : Fin 5 → Fin 5 → V →ᵃ[ℝ] ℝ} {c : Fin 5 → Fin 5 → ℝ}
    {p : Fin 5 → Fin 5 → V} (S : Setting F c p) {u v x y z : Fin 5}
    (h : Function.Injective ![u, v, x, y, z]) : Tri F p u v x y z ∨ Tri F p u v x z y :=
  (S.relabel (permOf _ h)).signs0

/-- Points in different anticones. Column `Y` of `v` holds the values at a point of the anticone of
`Y`; a point `x` of the body has the values `b`. If a multiple `t ≥ 0` of `x` is a combination of the
points, all coefficients are non-negative. -/
theorem coeff_nonneg (v : Fin 4 → Fin 4 → ℝ) (b m : Fin 4 → ℝ) (t : ℝ)
    (hv : ∀ Z Y, Z ≠ Y → v Z Y < 0) (h1 : ∀ Y, ∑ Z, v Z Y = 1) (hb : ∀ Z, 0 ≤ b Z)
    (hr : ∀ Z, ∑ Y, m Y * v Z Y = t * b Z) (ht : 0 ≤ t) : ∀ Y, 0 ≤ m Y := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨Y0, hY0⟩ := hcon
  let N : Finset (Fin 4) := Finset.univ.filter fun Y => m Y < 0
  have e1 : ∑ Y, m Y * ∑ Z ∈ N, v Z Y = t * ∑ Z ∈ N, b Z := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl fun Z _ => hr Z, Finset.sum_comm]
    exact Finset.sum_congr rfl fun Y _ => Finset.mul_sum _ _ _
  have e2 : 0 ≤ t * ∑ Z ∈ N, b Z := mul_nonneg ht (Finset.sum_nonneg fun Z _ => hb Z)
  have hneg : ∀ Y, m Y < 0 → m Y * ∑ Z ∈ N, v Z Y < 0 := by
    intro Y hY
    refine mul_neg_of_neg_of_pos hY ?_
    have e3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z => m Z < 0) fun Z => v Z Y
    rw [h1 Y] at e3
    have e4 : ∑ Z ∈ Finset.univ.filter (fun Z => ¬ m Z < 0), v Z Y ≤ 0 :=
      Finset.sum_nonpos fun Z hZ => (hv Z Y (by
        rintro rfl; exact (Finset.mem_filter.1 hZ).2 hY)).le
    show 0 < ∑ Z ∈ Finset.univ.filter (fun Z => m Z < 0), v Z Y
    linarith
  have e5 : ∑ Y, m Y * ∑ Z ∈ N, v Z Y < ∑ _Y : Fin 4, (0 : ℝ) := by
    refine Finset.sum_lt_sum (fun Y _ => ?_) ⟨Y0, Finset.mem_univ _, hneg Y0 hY0⟩
    rcases lt_or_ge (m Y) 0 with h | h
    · exact (hneg Y h).le
    · refine mul_nonpos_of_nonneg_of_nonpos h (Finset.sum_nonpos fun Z hZ => (hv Z Y ?_).le)
      rintro rfl
      exact absurd (Finset.mem_filter.1 hZ).2 (not_lt.2 h)
  rw [e1, Finset.sum_const_zero] at e5
  linarith

/-- Points of different anticones are affinely independent. -/
theorem coeff_zero (v : Fin 4 → Fin 4 → ℝ) (m : Fin 4 → ℝ)
    (hv : ∀ Z Y, Z ≠ Y → v Z Y < 0) (h1 : ∀ Y, ∑ Z, v Z Y = 1)
    (hr : ∀ Z, ∑ Y, m Y * v Z Y = 0) : ∀ Y, m Y = 0 := by
  have a := coeff_nonneg v 0 m 0 hv h1 (fun _ => le_rfl) (fun Z => by simp [hr Z]) le_rfl
  have b := coeff_nonneg v 0 (-m) 0 hv h1 (fun _ => le_rfl)
    (fun Z => by simp [neg_mul, Finset.sum_neg_distrib, hr Z]) le_rfl
  intro Y
  have := b Y
  simp only [Pi.neg_apply] at this
  exact le_antisymm (by linarith) (a Y)

/-- A point of the body and points of three different anticones are affinely independent. -/
theorem three_anticones {f : Fin 4 → V →ᵃ[ℝ] ℝ} (hf : ∀ x, f 0 x + f 1 x + f 2 x + f 3 x = 1)
    {x v0 v1 v2 : V} (hx : ∀ i, 0 ≤ f i x) (h0 : f 1 v0 < 0 ∧ f 2 v0 < 0 ∧ f 3 v0 < 0)
    (h1 : f 0 v1 < 0 ∧ f 2 v1 < 0 ∧ f 3 v1 < 0) (h2 : f 0 v2 < 0 ∧ f 1 v2 < 0 ∧ f 3 v2 < 0)
    {t m0 m1 m2 : ℝ} (hr : ∀ g : V →ᵃ[ℝ] ℝ, m0 * g v0 + m1 * g v1 + m2 * g v2 = t * g x) :
    t = 0 ∧ m0 = 0 ∧ m1 = 0 ∧ m2 = 0 := by
  -- the general case with `t ≥ 0`
  have key : ∀ t m0 m1 m2 : ℝ, (∀ g : V →ᵃ[ℝ] ℝ, m0 * g v0 + m1 * g v1 + m2 * g v2 = t * g x) →
      0 ≤ t → t = 0 ∧ m0 = 0 ∧ m1 = 0 ∧ m2 = 0 := by
    intro t m0 m1 m2 hr ht
    have hm := coeff_nonneg (fun Z Y => (![f Z v0, f Z v1, f Z v2, if Z = 3 then 4 else -1] : Fin 4 → ℝ) Y)
      (fun Z => f Z x) ![m0, m1, m2, 0] t (by
        intro Z Y hZY
        fin_cases Z <;> fin_cases Y <;> simp at hZY ⊢ <;> tauto) (by
        intro Y
        fin_cases Y <;> simp only [Fin.sum_univ_four] <;> simp
        · exact hf v0
        · exact hf v1
        · exact hf v2
        · norm_num) hx (by
        intro Z
        rw [← hr (f Z), Fin.sum_univ_four]
        simp) ht
    have a0 : 0 ≤ m0 := by simpa using hm 0
    have a1 : 0 ≤ m1 := by simpa using hm 1
    have a2 : 0 ≤ m2 := by simpa using hm 2
    have r := hr (f 3)
    have k := mul_nonneg ht (hx 3)
    have b0 := mul_nonneg a0 (neg_pos.2 h0.2.2).le
    have b1 := mul_nonneg a1 (neg_pos.2 h1.2.2).le
    have b2 := mul_nonneg a2 (neg_pos.2 h2.2.2).le
    have z0 : m0 = 0 := by
      have : m0 * -f 3 v0 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith [h0.2.2]
    have z1 : m1 = 0 := by
      have : m1 * -f 3 v1 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith [h1.2.2]
    have z2 : m2 = 0 := by
      have : m2 * -f 3 v2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith [h2.2.2]
    have o := hr (AffineMap.const ℝ V 1)
    simp [z0, z1, z2] at o
    exact ⟨o.symm, z0, z1, z2⟩
  rcases le_total 0 t with ht | ht
  · exact key t m0 m1 m2 hr ht
  · have := key (-t) (-m0) (-m1) (-m2) (fun g => by linarith [hr g]) (by linarith)
    simpa using this

/-! ### Affine dependence in 3-space -/

/-- The affine function as a linear functional of the lifted point. -/
def lin (f : V →ᵃ[ℝ] ℝ) : V × ℝ →ₗ[ℝ] ℝ :=
  f.linear.comp (LinearMap.fst ℝ V ℝ) + (f 0) • LinearMap.snd ℝ V ℝ

theorem lin_apply (f : V →ᵃ[ℝ] ℝ) (x : V) : lin f (x, 1) = f x := by
  have := f.map_vadd 0 x
  simp at this
  simp [lin, this]

theorem finrank_lift : Module.finrank ℝ (V × ℝ) = 4 := by simp

/-- Five points of 3-space are affinely dependent. -/
theorem five_dep (P : Fin 5 → V) : ∃ m : Fin 5 → ℝ, (∃ i, m i ≠ 0) ∧
    ∀ f : V →ᵃ[ℝ] ℝ, ∑ i, m i * f (P i) = 0 := by
  have h : ¬ LinearIndependent ℝ fun i => ((P i, 1) : V × ℝ) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [finrank_lift] at this
    simp at this
  obtain ⟨m, h1, h2⟩ := Fintype.not_linearIndependent_iff.1 h
  refine ⟨m, h2, fun f => ?_⟩
  have := congrArg (lin f) h1
  simpa only [map_sum, map_smul, lin_apply, smul_eq_mul, map_zero] using this

/-- Four points of a plane are affinely dependent. -/
theorem four_dep {G : V × ℝ →ₗ[ℝ] ℝ} (hG : G ≠ 0) (P : Fin 4 → V) (hP : ∀ i, G (P i, 1) = 0) :
    ∃ m : Fin 4 → ℝ, (∃ i, m i ≠ 0) ∧ ∀ f : V →ᵃ[ℝ] ℝ, ∑ i, m i * f (P i) = 0 := by
  have h : ¬ LinearIndependent ℝ fun i => ((P i, 1) : V × ℝ) := by
    intro h
    have h1 := h.span_eq_top_of_card_eq_finrank' (by rw [finrank_lift]; simp)
    apply hG
    have h2 : Submodule.span ℝ (Set.range fun i => ((P i, 1) : V × ℝ)) ≤ LinearMap.ker G := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hP i
    rw [h1, top_le_iff] at h2
    exact LinearMap.ker_eq_top.1 h2
  obtain ⟨m, h1, h2⟩ := Fintype.not_linearIndependent_iff.1 h
  refine ⟨m, h2, fun f => ?_⟩
  have := congrArg (lin f) h1
  simpa only [map_sum, map_smul, lin_apply, smul_eq_mul, map_zero] using this

/-- Through three points of 3-space there is a plane. -/
theorem exists_plane (P : Fin 3 → V) : ∃ G : V × ℝ →ₗ[ℝ] ℝ, G ≠ 0 ∧ ∀ i, G (P i, 1) = 0 := by
  have h : Submodule.span ℝ (Set.range fun i => ((P i, 1) : V × ℝ)) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have h1 := finrank_range_le_card (R := ℝ) fun i => ((P i, 1) : V × ℝ)
    rw [Set.finrank, h, finrank_top, finrank_lift] at h1
    simp at h1
  obtain ⟨G, h1, h2⟩ := Submodule.exists_le_ker_of_lt_top _ h
  exact ⟨G, h1, fun i => h2 (Submodule.subset_span ⟨i, rfl⟩)⟩

/-- If a linear functional does not have the same strict sign at two points, it vanishes at a point of
the segment between them. -/
theorem exists_zero_segment {a b : ℝ} (h : a * b ≤ 0) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    (1 - t) * a + t * b = 0 := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨0, le_rfl, zero_le_one, by
      rw [mul_self_eq_zero.1 (le_antisymm h (mul_self_nonneg a))]; ring⟩
  · have hd : a - b ≠ 0 := sub_ne_zero.2 hab
    refine ⟨a / (a - b), ?_, ?_, by field_simp; ring⟩
    · rcases lt_or_gt_of_ne hd with h1 | h1
      · exact div_nonneg_of_nonpos (by nlinarith) h1.le
      · exact div_nonneg (by nlinarith) h1.le
    · rcases lt_or_gt_of_ne hd with h1 | h1
      · rw [div_le_one_of_neg h1]; nlinarith
      · rw [div_le_one h1]; nlinarith

theorem segment_apply (f : V →ᵃ[ℝ] ℝ) (P Q : V) (t : ℝ) :
    f (AffineMap.lineMap P Q t) = (1 - t) * f P + t * f Q := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]

theorem segment_apply_lin (G : V × ℝ →ₗ[ℝ] ℝ) (P Q : V) (t : ℝ) :
    G (AffineMap.lineMap P Q t, 1) = (1 - t) * G (P, 1) + t * G (Q, 1) := by
  have : ((AffineMap.lineMap P Q t, 1) : V × ℝ) = (1 - t) • (P, 1) + t • (Q, 1) := by
    ext i
    · simp [AffineMap.lineMap_apply]; ring
    · simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem mix_neg {a b t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : a < 0) (hb : b < 0) :
    (1 - t) * a + t * b < 0 := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_neg_of_pos_of_neg h hb, mul_nonneg (sub_nonneg.2 h1) (neg_pos.2 ha).le]

/-! ### The two sign patterns are impossible -/

section Steps

variable {F : Fin 5 → Fin 5 → V →ᵃ[ℝ] ℝ} {c : Fin 5 → Fin 5 → ℝ} {p : Fin 5 → Fin 5 → V}

theorem Setting.self (S : Setting F c p) (X : Fin 5) (x : V) : F X X x = 0 := by
  linarith [S.anti X X x]

/-- `F X Z` is negative at the point of `u, Z`. -/
theorem Setting.outer (S : Setting F c p) {X u Z : Fin 5} (h1 : X ≠ u) (h2 : X ≠ Z) (h3 : u ≠ Z) :
    F X Z (p u Z) < 0 := by
  have := S.inner Z u X h3.symm h2.symm h1.symm
  rw [S.symm Z u] at this
  rw [S.anti Z X]; linarith

theorem Setting.outer' (S : Setting F c p) {X u Z : Fin 5} (h1 : X ≠ u) (h2 : X ≠ Z) (h3 : u ≠ Z) :
    F X Z (p Z u) < 0 := by
  rw [S.symm]; exact S.outer h1 h2 h3

theorem Setting.neg_of_pos (S : Setting F c p) {X Y : Fin 5} {x : V} (h : 0 < F Y X x) :
    F X Y x < 0 := by
  rw [S.anti Y X]; linarith

theorem Setting.inner' (S : Setting F c p) {X Y Z : Fin 5} (h1 : X ≠ Y) (h2 : X ≠ Z) (h3 : Y ≠ Z) :
    0 < F X Z (p Y X) := by
  rw [S.symm]; exact S.inner _ _ _ h1 h2 h3

/-- If every anticone of one body contains a point, there is a contradiction. The body is 4; its
anticones of 0, 1, 2, 3 contain the points of the pairs 12, 03, 01, 02. -/
theorem Setting.step_one (S : Setting F c p) (h1 : Tri F p 0 3 4 1 2) (h2 : Tri F p 0 1 4 2 3)
    (h3 : Tri F p 0 2 4 3 1) (h4 : Tri F p 1 2 4 0 3) : False := by
  obtain ⟨m, hm, hr⟩ : ∃ m : Fin 5 → ℝ, (∃ i, m i ≠ 0) ∧ (∀ f : V →ᵃ[ℝ] ℝ,
      ∑ i, m i * f ((![p 1 2, p 0 3, p 0 1, p 0 2, p 1 4] : Fin 5 → V) i) = 0) ∧ m 4 ≤ 0 := by
    obtain ⟨m, hm, hr⟩ := five_dep ![p 1 2, p 0 3, p 0 1, p 0 2, p 1 4]
    rcases le_total (m 4) 0 with h | h
    · exact ⟨m, hm, hr, h⟩
    · refine ⟨-m, ?_, fun f => ?_, by simpa using h⟩
      · obtain ⟨i, hi⟩ := hm; exact ⟨i, by simpa using hi⟩
      · have := hr f
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, this, neg_zero]
  obtain ⟨hr, h5⟩ := hr
  have hr' : ∀ f : V →ᵃ[ℝ] ℝ, m 0 * f (p 1 2) + m 1 * f (p 0 3) + m 2 * f (p 0 1) + m 3 * f (p 0 2) =
      -m 4 * f (p 1 4) := by
    intro f
    have := hr f
    rw [Fin.sum_univ_five] at this
    simp at this
    linarith
  have c40 := S.pos 4 0 (by decide)
  have c41 := S.pos 4 1 (by decide)
  have c42 := S.pos 4 2 (by decide)
  have c43 := S.pos 4 3 (by decide)
  have hone : ∀ x, c 4 0 * F 4 0 x + c 4 1 * F 4 1 x + c 4 2 * F 4 2 x + c 4 3 * F 4 3 x = 1 := by
    intro x
    have := S.one 4 x
    rw [Fin.sum_univ_five, S.self] at this; linarith
  have hnn := coeff_nonneg
    (fun Z Y => (![c 4 0, c 4 1, c 4 2, c 4 3] : Fin 4 → ℝ) Z *
      ((![F 4 0, F 4 1, F 4 2, F 4 3] : Fin 4 → V →ᵃ[ℝ] ℝ) Z)
        ((![p 1 2, p 0 3, p 0 1, p 0 2] : Fin 4 → V) Y))
    (fun Z => (![c 4 0, c 4 1, c 4 2, c 4 3] : Fin 4 → ℝ) Z *
      ((![F 4 0, F 4 1, F 4 2, F 4 3] : Fin 4 → V →ᵃ[ℝ] ℝ) Z) (p 1 4))
    ![m 0, m 1, m 2, m 3] (-m 4) (by
      intro Z Y hZY
      fin_cases Z <;> fin_cases Y <;> try exact absurd rfl hZY
      · exact mul_neg_of_pos_of_neg c40 (S.outer' (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c40 (S.outer' (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c40 (S.outer' (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c41 (S.outer' (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c41 (S.outer (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c41 (S.neg_of_pos h3.2.2)
      · exact mul_neg_of_pos_of_neg c42 (S.outer (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c42 (S.neg_of_pos h1.2.2)
      · exact mul_neg_of_pos_of_neg c42 (S.outer (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c43 (S.neg_of_pos h4.2.2)
      · exact mul_neg_of_pos_of_neg c43 (S.outer (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c43 (S.neg_of_pos h2.2.2)) (by
      intro Y
      rw [Fin.sum_univ_four]
      exact hone _) (by
      intro Z
      fin_cases Z
      · exact (mul_pos c40 (S.inner' (by decide) (by decide) (by decide))).le
      · refine (mul_eq_zero_of_right _ ?_).symm.le
        change F 4 1 (p 1 4) = 0
        rw [S.symm]; exact S.zero 4 1 (by decide)
      · exact (mul_pos c42 (S.inner' (by decide) (by decide) (by decide))).le
      · exact (mul_pos c43 (S.inner' (by decide) (by decide) (by decide))).le) (by
      intro Z
      have h6 := hr' ((![F 4 0, F 4 1, F 4 2, F 4 3] : Fin 4 → V →ᵃ[ℝ] ℝ) Z)
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination ((![c 4 0, c 4 1, c 4 2, c 4 3] : Fin 4 → ℝ) Z) * h6) (by linarith)
  have m0 : 0 ≤ m 0 := hnn 0
  have m1 : 0 ≤ m 1 := hnn 1
  have m2 : 0 ≤ m 2 := hnn 2
  have m3 : 0 ≤ m 3 := hnn 3
  -- the function of the body 3
  have hD : ∀ x, c 3 1 * F 3 1 x + c 3 4 * F 3 4 x = 1 + c 3 0 * F 0 3 x + c 3 2 * F 2 3 x := by
    intro x
    have := S.one 3 x
    rw [Fin.sum_univ_five, S.self, S.anti 0 3, S.anti 2 3] at this; linarith
  have d0 := S.pos 3 0 (by decide)
  have d1 := S.pos 3 1 (by decide)
  have d2 := S.pos 3 2 (by decide)
  have d4 := S.pos 3 4 (by decide)
  have g0 : 0 < c 3 1 * F 3 1 (p 1 2) + c 3 4 * F 3 4 (p 1 2) := by
    rw [hD]
    linarith [mul_pos d0 h4.2.1, mul_pos d2 (S.inner' (X := 2) (Y := 1) (Z := 3) (by decide) (by decide)
      (by decide))]
  have g1 : 0 < c 3 1 * F 3 1 (p 0 3) + c 3 4 * F 3 4 (p 0 3) := by
    linarith [mul_pos d1 (S.inner' (X := 3) (Y := 0) (Z := 1) (by decide) (by decide) (by decide)),
      mul_pos d4 (S.inner' (X := 3) (Y := 0) (Z := 4) (by decide) (by decide) (by decide))]
  have g2 : 0 < c 3 1 * F 3 1 (p 0 1) + c 3 4 * F 3 4 (p 0 1) := by
    rw [hD]
    linarith [mul_pos d0 (S.inner 0 1 3 (by decide) (by decide) (by decide)), mul_pos d2 h2.2.1]
  have g3 : 0 < c 3 1 * F 3 1 (p 0 2) + c 3 4 * F 3 4 (p 0 2) := by
    rw [hD]
    linarith [mul_pos d0 (S.inner 0 2 3 (by decide) (by decide) (by decide)),
      mul_pos d2 (S.inner' (X := 2) (Y := 0) (Z := 3) (by decide) (by decide) (by decide))]
  have g4 : c 3 1 * F 3 1 (p 1 4) + c 3 4 * F 3 4 (p 1 4) < 0 := by
    linarith [mul_neg_of_pos_of_neg d1 (S.outer' (X := 3) (u := 4) (Z := 1) (by decide) (by decide)
      (by decide)), mul_neg_of_pos_of_neg d4 (S.outer (X := 3) (u := 1) (Z := 4) (by decide)
      (by decide) (by decide))]
  have e : m 0 * (c 3 1 * F 3 1 (p 1 2) + c 3 4 * F 3 4 (p 1 2)) +
      m 1 * (c 3 1 * F 3 1 (p 0 3) + c 3 4 * F 3 4 (p 0 3)) +
      m 2 * (c 3 1 * F 3 1 (p 0 1) + c 3 4 * F 3 4 (p 0 1)) +
      m 3 * (c 3 1 * F 3 1 (p 0 2) + c 3 4 * F 3 4 (p 0 2)) +
      (-m 4) * -(c 3 1 * F 3 1 (p 1 4) + c 3 4 * F 3 4 (p 1 4)) = 0 := by
    linear_combination c 3 1 * hr' (F 3 1) + c 3 4 * hr' (F 3 4)
  have k0 := mul_nonneg m0 g0.le
  have k1 := mul_nonneg m1 g1.le
  have k2 := mul_nonneg m2 g2.le
  have k3 := mul_nonneg m3 g3.le
  have k4 := mul_nonneg (neg_nonneg.2 h5) (neg_pos.2 g4).le
  have z0 : m 0 = 0 := (mul_eq_zero.1 (by linarith)).resolve_right g0.ne'
  have z1 : m 1 = 0 := (mul_eq_zero.1 (by linarith)).resolve_right g1.ne'
  have z2 : m 2 = 0 := (mul_eq_zero.1 (by linarith)).resolve_right g2.ne'
  have z3 : m 3 = 0 := (mul_eq_zero.1 (by linarith)).resolve_right g3.ne'
  have z4 : m 4 = 0 := neg_eq_zero.1 ((mul_eq_zero.1 (by linarith)).resolve_right (neg_pos.2 g4).ne')
  obtain ⟨i, hi⟩ := hm
  fin_cases i
  · exact hi z0
  · exact hi z1
  · exact hi z2
  · exact hi z3
  · exact hi z4

/-- The remaining pattern, a five-cycle, is impossible too. -/
theorem Setting.step_three (S : Setting F c p) (h01 : Tri F p 0 1 4 3 2) (h02 : Tri F p 0 2 4 3 1)
    (h03 : Tri F p 0 3 2 1 4) (h04 : Tri F p 0 4 2 1 3) (h13 : Tri F p 1 3 0 4 2)
    (h23 : Tri F p 2 3 1 0 4) : False := by
  have c10 := S.pos 1 0 (by decide)
  have c12 := S.pos 1 2 (by decide)
  have c13 := S.pos 1 3 (by decide)
  have c14 := S.pos 1 4 (by decide)
  have c40 := S.pos 4 0 (by decide)
  have c41 := S.pos 4 1 (by decide)
  have c42 := S.pos 4 2 (by decide)
  have c43 := S.pos 4 3 (by decide)
  -- three anticones of the body 1, of the labels 3, 0, 4
  have hB : ∀ {x v0 v1 v2 : V}, (0 ≤ F 1 3 x ∧ 0 ≤ F 1 0 x ∧ 0 ≤ F 1 4 x ∧ 0 ≤ F 1 2 x) →
      (F 1 0 v0 < 0 ∧ F 1 4 v0 < 0 ∧ F 1 2 v0 < 0) → (F 1 3 v1 < 0 ∧ F 1 4 v1 < 0 ∧ F 1 2 v1 < 0) →
      (F 1 3 v2 < 0 ∧ F 1 0 v2 < 0 ∧ F 1 2 v2 < 0) → ∀ {t m0 m1 m2 : ℝ},
      (∀ g : V →ᵃ[ℝ] ℝ, m0 * g v0 + m1 * g v1 + m2 * g v2 = t * g x) →
      t = 0 ∧ m0 = 0 ∧ m1 = 0 ∧ m2 = 0 := by
    intro x v0 v1 v2 hx h0 h1 h2 t m0 m1 m2 hr
    refine three_anticones (f := ![c 1 3 • F 1 3, c 1 0 • F 1 0, c 1 4 • F 1 4, c 1 2 • F 1 2])
      (fun x => ?_) (fun i => ?_) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hr
    · have := S.one 1 x
      rw [Fin.sum_univ_five, S.self] at this
      simp; linarith
    · fin_cases i
      · exact mul_nonneg c13.le hx.1
      · exact mul_nonneg c10.le hx.2.1
      · exact mul_nonneg c14.le hx.2.2.1
      · exact mul_nonneg c12.le hx.2.2.2
    · exact mul_neg_of_pos_of_neg c10 h0.1
    · exact mul_neg_of_pos_of_neg c14 h0.2.1
    · exact mul_neg_of_pos_of_neg c12 h0.2.2
    · exact mul_neg_of_pos_of_neg c13 h1.1
    · exact mul_neg_of_pos_of_neg c14 h1.2.1
    · exact mul_neg_of_pos_of_neg c12 h1.2.2
    · exact mul_neg_of_pos_of_neg c13 h2.1
    · exact mul_neg_of_pos_of_neg c10 h2.2.1
    · exact mul_neg_of_pos_of_neg c12 h2.2.2
  -- three anticones of the body 4, of the labels 3, 2, 1
  have hE : ∀ {x v0 v1 v2 : V}, (0 ≤ F 4 3 x ∧ 0 ≤ F 4 2 x ∧ 0 ≤ F 4 1 x ∧ 0 ≤ F 4 0 x) →
      (F 4 2 v0 < 0 ∧ F 4 1 v0 < 0 ∧ F 4 0 v0 < 0) → (F 4 3 v1 < 0 ∧ F 4 1 v1 < 0 ∧ F 4 0 v1 < 0) →
      (F 4 3 v2 < 0 ∧ F 4 2 v2 < 0 ∧ F 4 0 v2 < 0) → ∀ {t m0 m1 m2 : ℝ},
      (∀ g : V →ᵃ[ℝ] ℝ, m0 * g v0 + m1 * g v1 + m2 * g v2 = t * g x) →
      t = 0 ∧ m0 = 0 ∧ m1 = 0 ∧ m2 = 0 := by
    intro x v0 v1 v2 hx h0 h1 h2 t m0 m1 m2 hr
    refine three_anticones (f := ![c 4 3 • F 4 3, c 4 2 • F 4 2, c 4 1 • F 4 1, c 4 0 • F 4 0])
      (fun x => ?_) (fun i => ?_) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hr
    · have := S.one 4 x
      rw [Fin.sum_univ_five, S.self] at this
      simp; linarith
    · fin_cases i
      · exact mul_nonneg c43.le hx.1
      · exact mul_nonneg c42.le hx.2.1
      · exact mul_nonneg c41.le hx.2.2.1
      · exact mul_nonneg c40.le hx.2.2.2
    · exact mul_neg_of_pos_of_neg c42 h0.1
    · exact mul_neg_of_pos_of_neg c41 h0.2.1
    · exact mul_neg_of_pos_of_neg c40 h0.2.2
    · exact mul_neg_of_pos_of_neg c43 h1.1
    · exact mul_neg_of_pos_of_neg c41 h1.2.1
    · exact mul_neg_of_pos_of_neg c40 h1.2.2
    · exact mul_neg_of_pos_of_neg c43 h2.1
    · exact mul_neg_of_pos_of_neg c42 h2.2.1
    · exact mul_neg_of_pos_of_neg c40 h2.2.2
  -- the points of the bodies 1 and 4
  have b01 : 0 ≤ F 1 3 (p 0 1) ∧ 0 ≤ F 1 0 (p 0 1) ∧ 0 ≤ F 1 4 (p 0 1) ∧ 0 ≤ F 1 2 (p 0 1) :=
    ⟨(S.inner' (by decide) (by decide) (by decide)).le, by
      rw [S.symm]; exact (S.zero 1 0 (by decide)).symm.le,
      (S.inner' (by decide) (by decide) (by decide)).le, (S.inner' (by decide) (by decide) (by decide)).le⟩
  have b13 : 0 ≤ F 1 3 (p 1 3) ∧ 0 ≤ F 1 0 (p 1 3) ∧ 0 ≤ F 1 4 (p 1 3) ∧ 0 ≤ F 1 2 (p 1 3) :=
    ⟨(S.zero 1 3 (by decide)).symm.le, (S.inner _ _ _ (by decide) (by decide) (by decide)).le,
      (S.inner _ _ _ (by decide) (by decide) (by decide)).le,
      (S.inner _ _ _ (by decide) (by decide) (by decide)).le⟩
  have e04 : 0 ≤ F 4 3 (p 0 4) ∧ 0 ≤ F 4 2 (p 0 4) ∧ 0 ≤ F 4 1 (p 0 4) ∧ 0 ≤ F 4 0 (p 0 4) :=
    ⟨(S.inner' (by decide) (by decide) (by decide)).le, (S.inner' (by decide) (by decide) (by decide)).le,
      (S.inner' (by decide) (by decide) (by decide)).le, by
      rw [S.symm]; exact (S.zero 4 0 (by decide)).symm.le⟩
  -- the points in the anticones of the body 1
  have a04 : F 1 0 (p 0 4) < 0 ∧ F 1 4 (p 0 4) < 0 ∧ F 1 2 (p 0 4) < 0 :=
    ⟨S.outer' (by decide) (by decide) (by decide), S.outer (by decide) (by decide) (by decide),
      S.neg_of_pos h04.1⟩
  have a23 : F 1 3 (p 2 3) < 0 ∧ F 1 4 (p 2 3) < 0 ∧ F 1 2 (p 2 3) < 0 :=
    ⟨S.outer (by decide) (by decide) (by decide), S.neg_of_pos h23.2.2,
      S.outer' (by decide) (by decide) (by decide)⟩
  have a02 : F 1 3 (p 0 2) < 0 ∧ F 1 0 (p 0 2) < 0 ∧ F 1 2 (p 0 2) < 0 :=
    ⟨S.neg_of_pos h02.2.1, S.outer' (by decide) (by decide) (by decide),
      S.outer (by decide) (by decide) (by decide)⟩
  have a03 : F 1 3 (p 0 3) < 0 ∧ F 1 0 (p 0 3) < 0 ∧ F 1 2 (p 0 3) < 0 :=
    ⟨S.outer (by decide) (by decide) (by decide), S.outer' (by decide) (by decide) (by decide),
      S.neg_of_pos h03.1⟩
  -- the points in the anticones of the body 4
  have q01 : F 4 2 (p 0 1) < 0 ∧ F 4 1 (p 0 1) < 0 ∧ F 4 0 (p 0 1) < 0 :=
    ⟨S.neg_of_pos h01.2.2, S.outer (by decide) (by decide) (by decide),
      S.outer' (by decide) (by decide) (by decide)⟩
  have q02 : F 4 2 (p 0 2) < 0 ∧ F 4 1 (p 0 2) < 0 ∧ F 4 0 (p 0 2) < 0 :=
    ⟨S.outer (by decide) (by decide) (by decide), S.neg_of_pos h02.2.2,
      S.outer' (by decide) (by decide) (by decide)⟩
  have q03 : F 4 3 (p 0 3) < 0 ∧ F 4 1 (p 0 3) < 0 ∧ F 4 0 (p 0 3) < 0 :=
    ⟨S.outer (by decide) (by decide) (by decide), S.neg_of_pos h03.2.1,
      S.outer' (by decide) (by decide) (by decide)⟩
  have q13 : F 4 3 (p 1 3) < 0 ∧ F 4 1 (p 1 3) < 0 ∧ F 4 0 (p 1 3) < 0 :=
    ⟨S.outer (by decide) (by decide) (by decide), S.outer' (by decide) (by decide) (by decide),
      S.neg_of_pos h13.1⟩
  have q23 : F 4 3 (p 2 3) < 0 ∧ F 4 2 (p 2 3) < 0 ∧ F 4 0 (p 2 3) < 0 :=
    ⟨S.outer (by decide) (by decide) (by decide), S.outer' (by decide) (by decide) (by decide),
      S.neg_of_pos h23.2.1⟩
  -- the plane through three of the points
  obtain ⟨G, hG0, hG⟩ := exists_plane ![p 0 1, p 0 4, p 2 3]
  have G01 : G (p 0 1, 1) = 0 := hG 0
  have G04 : G (p 0 4, 1) = 0 := hG 1
  have G23 : G (p 2 3, 1) = 0 := hG 2
  have s1 : 0 < G (p 0 2, 1) * G (p 0 3, 1) := by
    by_contra hcon
    obtain ⟨t, t0, t1, ht⟩ := exists_zero_segment (not_lt.1 hcon)
    obtain ⟨m, ⟨i, hi⟩, hr⟩ := four_dep hG0 ![p 0 1, p 0 4, p 2 3, AffineMap.lineMap (p 0 2) (p 0 3) t]
      (by intro i; fin_cases i
          · exact G01
          · exact G04
          · exact G23
          · exact (segment_apply_lin G _ _ _).trans ht)
    obtain ⟨z0, z1, z2, z3⟩ := hB b01 a04 a23
      (v2 := AffineMap.lineMap (p 0 2) (p 0 3) t) (t := -m 0) (m0 := m 1) (m1 := m 2) (m2 := m 3)
      ⟨by rw [segment_apply]; exact mix_neg t0 t1 a02.1 a03.1,
        by rw [segment_apply]; exact mix_neg t0 t1 a02.2.1 a03.2.1,
        by rw [segment_apply]; exact mix_neg t0 t1 a02.2.2 a03.2.2⟩ (by
        intro g
        have := hr g
        rw [Fin.sum_univ_four] at this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
        linarith)
    fin_cases i
    · exact hi (neg_eq_zero.1 z0)
    · exact hi z1
    · exact hi z2
    · exact hi z3
  have s2 : 0 < G (p 0 3, 1) * G (p 1 3, 1) := by
    by_contra hcon
    obtain ⟨t, t0, t1, ht⟩ := exists_zero_segment (not_lt.1 hcon)
    obtain ⟨m, ⟨i, hi⟩, hr⟩ := four_dep hG0 ![p 0 1, p 0 4, p 2 3, AffineMap.lineMap (p 0 3) (p 1 3) t]
      (by intro i; fin_cases i
          · exact G01
          · exact G04
          · exact G23
          · exact (segment_apply_lin G _ _ _).trans ht)
    obtain ⟨z0, z1, z2, z3⟩ := hE e04 q01 (v1 := AffineMap.lineMap (p 0 3) (p 1 3) t) (v2 := p 2 3)
      (t := -m 1) (m0 := m 0) (m1 := m 3) (m2 := m 2)
      ⟨by rw [segment_apply]; exact mix_neg t0 t1 q03.1 q13.1,
        by rw [segment_apply]; exact mix_neg t0 t1 q03.2.1 q13.2.1,
        by rw [segment_apply]; exact mix_neg t0 t1 q03.2.2 q13.2.2⟩ q23 (by
        intro g
        have := hr g
        rw [Fin.sum_univ_four] at this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
        linarith)
    fin_cases i
    · exact hi z1
    · exact hi (neg_eq_zero.1 z0)
    · exact hi z3
    · exact hi z2
  have s3 : 0 < G (p 0 2, 1) * G (p 1 3, 1) := by
    have h1 : 0 < (G (p 0 2, 1) * G (p 1 3, 1)) * (G (p 0 3, 1) * G (p 0 3, 1)) := by
      have := mul_pos s1 s2
      linarith
    by_contra h2
    linarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h2)) (mul_self_nonneg (G (p 0 3, 1)))]
  -- a dependence of five of the points
  obtain ⟨m, ⟨i, hi⟩, hr⟩ := five_dep ![p 0 1, p 0 4, p 2 3, p 0 2, p 1 3]
  have hrG : m 3 * G (p 0 2, 1) + m 4 * G (p 1 3, 1) = 0 := by
    let g : V →ᵃ[ℝ] ℝ := (G.comp (LinearMap.inl ℝ V ℝ)).toAffineMap + AffineMap.const ℝ V (G (0, 1))
    have hg : ∀ x : V, g x = G (x, 1) := by
      intro x
      have : ((x, 1) : V × ℝ) = (x, 0) + (0, 1) := by simp
      rw [this, map_add]; simp [g]
    have := hr g
    rw [Fin.sum_univ_five] at this
    simp only [hg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    rw [G01, G04, G23] at this
    linarith
  have hr' : ∀ g : V →ᵃ[ℝ] ℝ, m 0 * g (p 0 1) + m 1 * g (p 0 4) + m 2 * g (p 2 3) + m 3 * g (p 0 2) +
      m 4 * g (p 1 3) = 0 := by
    intro g
    have := hr g
    rw [Fin.sum_univ_five] at this
    simpa using this
  -- with positive coefficient at `p 0 2` and negative at `p 1 3` there is a contradiction
  have key : ∀ x y z s q : ℝ, 0 < s → 0 < q → (∀ g : V →ᵃ[ℝ] ℝ, x * g (p 0 1) + y * g (p 0 4) +
      z * g (p 2 3) + s * g (p 0 2) = q * g (p 1 3)) → False := by
    intro x y z s q hs hq h
    rcases le_or_gt 0 x with hx | hx
    · have hd : 0 < x + s := by linarith
      have u0 : 0 ≤ s / (x + s) := (div_pos hs hd).le
      have u1 : s / (x + s) ≤ 1 := (div_le_one hd).2 (by linarith)
      obtain ⟨-, -, z1, -⟩ := hE e04 (v0 := AffineMap.lineMap (p 0 1) (p 0 2) (s / (x + s)))
        (v1 := p 1 3) (v2 := p 2 3) (t := y) (m0 := -(x + s)) (m1 := q) (m2 := -z)
        ⟨by rw [segment_apply]; exact mix_neg u0 u1 q01.1 q02.1,
          by rw [segment_apply]; exact mix_neg u0 u1 q01.2.1 q02.2.1,
          by rw [segment_apply]; exact mix_neg u0 u1 q01.2.2 q02.2.2⟩ q13 q23 (by
          intro g
          have h1 := h g
          have h2 : (x + s) * ((1 - s / (x + s)) * g (p 0 1) + s / (x + s) * g (p 0 2)) =
              x * g (p 0 1) + s * g (p 0 2) := by field_simp; ring
          rw [segment_apply]
          linarith)
      linarith
    · have hd : 0 < q + -x := by linarith
      have u0 : 0 ≤ -x / (q + -x) := (div_pos (by linarith) hd).le
      have u1 : 0 ≤ 1 - -x / (q + -x) := sub_nonneg.2 ((div_le_one hd).2 (by linarith))
      obtain ⟨-, -, -, z1⟩ := hB (x := AffineMap.lineMap (p 1 3) (p 0 1) (-x / (q + -x)))
        ⟨by rw [segment_apply]; exact add_nonneg (mul_nonneg u1 b13.1) (mul_nonneg u0 b01.1),
          by rw [segment_apply]; exact add_nonneg (mul_nonneg u1 b13.2.1) (mul_nonneg u0 b01.2.1),
          by rw [segment_apply]; exact add_nonneg (mul_nonneg u1 b13.2.2.1) (mul_nonneg u0 b01.2.2.1),
          by rw [segment_apply]; exact add_nonneg (mul_nonneg u1 b13.2.2.2) (mul_nonneg u0 b01.2.2.2)⟩
        a04 a23 a02 (t := q + -x) (m0 := y) (m1 := z) (m2 := s) (by
          intro g
          have h1 := h g
          have h2 : (q + -x) * ((1 - -x / (q + -x)) * g (p 1 3) + -x / (q + -x) * g (p 0 1)) =
              q * g (p 1 3) + -x * g (p 0 1) := by field_simp; ring
          rw [segment_apply]
          linarith)
      linarith
  rcases lt_trichotomy (m 3) 0 with h3 | h3 | h3
  · -- change all signs
    have h4 : 0 < m 4 := by
      by_contra h4
      have k1 : m 3 * (G (p 0 2, 1) * G (p 1 3, 1)) + m 4 * (G (p 1 3, 1) * G (p 1 3, 1)) = 0 := by
        linear_combination G (p 1 3, 1) * hrG
      linarith [mul_neg_of_neg_of_pos h3 s3,
        mul_nonneg (neg_nonneg.2 (not_lt.1 h4)) (mul_self_nonneg (G (p 1 3, 1)))]
    exact key (-m 0) (-m 1) (-m 2) (-m 3) (m 4) (by linarith) h4 fun g => by linarith [hr' g]
  · have h4 : m 4 = 0 := by
      rw [h3, zero_mul, zero_add] at hrG
      rcases mul_eq_zero.1 hrG with h | h
      · exact h
      · rw [h, mul_zero] at s3; exact absurd s3 (lt_irrefl 0)
    obtain ⟨z0, z1, z2, -⟩ := hB b01 a04 a23 a02 (t := -m 0) (m0 := m 1) (m1 := m 2) (m2 := 0) (by
      intro g
      have := hr' g
      rw [h3, h4] at this; linarith)
    fin_cases i
    · exact hi (neg_eq_zero.1 z0)
    · exact hi z1
    · exact hi z2
    · exact hi h3
    · exact hi h4
  · have h4 : m 4 < 0 := by
      by_contra h4
      have k1 : m 3 * (G (p 0 2, 1) * G (p 1 3, 1)) + m 4 * (G (p 1 3, 1) * G (p 1 3, 1)) = 0 := by
        linear_combination G (p 1 3, 1) * hrG
      linarith [mul_pos h3 s3, mul_nonneg (not_lt.1 h4) (mul_self_nonneg (G (p 1 3, 1)))]
    exact key (m 0) (m 1) (m 2) (m 3) (-m 4) h3 (by linarith) fun g => by linarith [hr' g]

end Steps

/-! ### Every sign pattern is one of the two -/

/-- The number (0 to 9) of a set of three labels, given by its bit mask. -/
def setNo (s : ℕ) : ℕ :=
  match s with
  | 7 => 0 | 11 => 1 | 19 => 2 | 13 => 3 | 21 => 4 | 25 => 5 | 14 => 6 | 22 => 7 | 26 => 8 | _ => 9

/-- The number (0 to 9) of the set of three labels `x, y, z`. -/
def tripleNo (x y z : Fin 5) : ℕ := setNo (2 ^ x.val + 2 ^ y.val + 2 ^ z.val)

/-- `x, y, z` is an even permutation of the increasing order. -/
def evenOrder (x y z : Fin 5) : Bool := (x < y) ^^ (y < z) ^^ (x < z)

/-- The sign pattern with number `m`: bit `k` says that the triple with number `k` is in increasing
cyclic order at the point of the other two labels. -/
def pat (m : ℕ) (x y z : Fin 5) : Bool := evenOrder x y z == m.testBit (tripleNo x y z)

def patOne (m : ℕ) (a b c d e : Fin 5) : Bool :=
  pat m e b c && pat m e c d && pat m e d b && pat m e a d

def patThree (m : ℕ) (a b c d e : Fin 5) : Bool :=
  pat m e d c && pat m e d b && pat m c b e && pat m c b d && pat m a e c && pat m b a e

def distinct5 (a b c d e : Fin 5) : Bool :=
  a != b && a != c && a != d && a != e && b != c && b != d && b != e && c != d && c != e && d != e

def fives : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap fun a => (List.finRange 5).flatMap fun b =>
    (List.finRange 5).flatMap fun c => (List.finRange 5).flatMap fun d =>
      ((List.finRange 5).filter fun e => distinct5 a b c d e).map fun e => (a, b, c, d, e)

/-- Each of the 1024 patterns contains one of the two, for some naming of the labels. -/
theorem patterns : (List.range 1024).all (fun m => fives.any fun s =>
    patOne m s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ||
      patThree m s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) = true := by decide +kernel

theorem injective_of_distinct5 {a b c d e : Fin 5} (h : distinct5 a b c d e = true) :
    Function.Injective ![a, b, c, d, e] := by
  simp only [distinct5, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hij; first | exact absurd hij ‹_› | exact absurd hij.symm ‹_›)

theorem mem_fives {s : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5} (h : s ∈ fives) :
    distinct5 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = true := by
  simp only [fives, List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨a, -, b, -, c, -, d, -, e, ⟨-, h⟩, rfl⟩ := h
  exact h

/-- The ten ways to write five labels as an increasing pair and an increasing triple. -/
def isIncreasing (u v x y z : Fin 5) : Bool :=
    (u == 3 && v == 4 && x == 0 && y == 1 && z == 2) ||
    (u == 2 && v == 4 && x == 0 && y == 1 && z == 3) ||
    (u == 2 && v == 3 && x == 0 && y == 1 && z == 4) ||
    (u == 1 && v == 4 && x == 0 && y == 2 && z == 3) ||
    (u == 1 && v == 3 && x == 0 && y == 2 && z == 4) ||
    (u == 1 && v == 2 && x == 0 && y == 3 && z == 4) ||
    (u == 0 && v == 4 && x == 1 && y == 2 && z == 3) ||
    (u == 0 && v == 3 && x == 1 && y == 2 && z == 4) ||
    (u == 0 && v == 2 && x == 1 && y == 3 && z == 4) ||
    (u == 0 && v == 1 && x == 2 && y == 3 && z == 4)

theorem increasing_cases : ∀ u v x y z : Fin 5, (!distinct5 u v x y z || !decide (u < v) ||
    !decide (x < y) || !decide (y < z) || isIncreasing u v x y z) = true := by
  decide +kernel

/-- The sign patterns of the setting are among the 1024. -/
theorem Setting.exists_pattern {F : Fin 5 → Fin 5 → V →ᵃ[ℝ] ℝ} {c : Fin 5 → Fin 5 → ℝ}
    {p : Fin 5 → Fin 5 → V} (S : Setting F c p) : ∃ m < 1024, ∀ u v x y z : Fin 5,
      Function.Injective ![u, v, x, y, z] → pat m x y z = true → Tri F p u v x y z := by
  classical
  let T : Fin 10 → Prop := ![Tri F p 3 4 0 1 2, Tri F p 2 4 0 1 3, Tri F p 2 3 0 1 4,
    Tri F p 1 4 0 2 3, Tri F p 1 3 0 2 4, Tri F p 1 2 0 3 4, Tri F p 0 4 1 2 3, Tri F p 0 3 1 2 4,
    Tri F p 0 2 1 3 4, Tri F p 0 1 2 3 4]
  let m := Nat.ofBits fun i => decide (T i)
  have hbit : ∀ i : Fin 10, m.testBit i = true ↔ T i := fun i => by
    rw [Nat.testBit_ofBits_lt _ _ i.2]; simp
  refine ⟨m, Nat.ofBits_lt_two_pow _, ?_⟩
  -- rotation and exchange of the two labels of the point
  have rot : ∀ {u v x y z}, Tri F p u v x y z → Tri F p u v y z x := fun h => ⟨h.2.1, h.2.2, h.1⟩
  have swp : ∀ {u v x y z}, Tri F p u v x y z → Tri F p v u x y z := fun {u v _ _ _} h => by
    unfold Tri at h ⊢; rwa [S.symm v u]
  -- increasing triples
  have inc : ∀ u v x y z : Fin 5, u < v → x < y → y < z → Function.Injective ![u, v, x, y, z] →
      (m.testBit (tripleNo x y z) = true ↔ Tri F p u v x y z) := by
    intro u v x y z h1 h2 h3 h4
    have n1 : u ≠ x := h4.ne (a₁ := 0) (a₂ := 2) (by decide)
    have n2 : u ≠ y := h4.ne (a₁ := 0) (a₂ := 3) (by decide)
    have n3 : u ≠ z := h4.ne (a₁ := 0) (a₂ := 4) (by decide)
    have n4 : v ≠ x := h4.ne (a₁ := 1) (a₂ := 2) (by decide)
    have n5 : v ≠ y := h4.ne (a₁ := 1) (a₂ := 3) (by decide)
    have n6 : v ≠ z := h4.ne (a₁ := 1) (a₂ := 4) (by decide)
    have h5 : distinct5 u v x y z = true := by
      simp [distinct5, n1, n2, n3, n4, n5, n6, h1.ne, h2.ne, h3.ne, (h2.trans h3).ne]
    have := increasing_cases u v x y z
    simp only [h5, h1, h2, h3, decide_true, Bool.not_true, Bool.false_or, isIncreasing, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq] at this
    rcases this with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    · exact hbit 0
    · exact hbit 1
    · exact hbit 2
    · exact hbit 3
    · exact hbit 4
    · exact hbit 5
    · exact hbit 6
    · exact hbit 7
    · exact hbit 8
    · exact hbit 9
  -- all orders of the triple, with `u < v`
  have ord : ∀ u v x y z : Fin 5, u < v → Function.Injective ![u, v, x, y, z] →
      pat m x y z = true → Tri F p u v x y z := by
    intro u v x y z h1 h2 h3
    have hs := S.signs h2
    have d1 : x ≠ y := h2.ne (a₁ := 2) (a₂ := 3) (by decide)
    have d2 : x ≠ z := h2.ne (a₁ := 2) (a₂ := 4) (by decide)
    have d3 : y ≠ z := h2.ne (a₁ := 3) (a₂ := 4) (by decide)
    have excl : ∀ {x y z}, Tri F p u v x y z → Tri F p u v x z y → False := fun {x y z} a b => by
      have := S.anti x y (p u v)
      linarith [a.1, b.2.2]
    have jxzy : Function.Injective ![u, v, x, z, y] := by
      have := h2.comp (show Function.Injective ![0, 1, 2, 4, 3] by decide)
      convert this using 1
      ext t; fin_cases t <;> rfl
    have jzxy : Function.Injective ![u, v, z, x, y] := by
      have := h2.comp (show Function.Injective ![0, 1, 4, 2, 3] by decide)
      convert this using 1
      ext t; fin_cases t <;> rfl
    have jyxz : Function.Injective ![u, v, y, x, z] := by
      have := h2.comp (show Function.Injective ![0, 1, 3, 2, 4] by decide)
      convert this using 1
      ext t; fin_cases t <;> rfl
    have jyzx : Function.Injective ![u, v, y, z, x] := by
      have := h2.comp (show Function.Injective ![0, 1, 3, 4, 2] by decide)
      convert this using 1
      ext t; fin_cases t <;> rfl
    have jzyx : Function.Injective ![u, v, z, y, x] := by
      have := h2.comp (show Function.Injective ![0, 1, 4, 3, 2] by decide)
      convert this using 1
      ext t; fin_cases t <;> rfl
    simp only [pat, beq_iff_eq] at h3
    rcases lt_or_gt_of_ne d1 with a | a <;> rcases lt_or_gt_of_ne d3 with b | b <;>
      rcases lt_or_gt_of_ne d2 with e | e
    · -- x < y < z
      rw [show evenOrder x y z = true by simp [evenOrder, a, b, e]] at h3
      exact (inc u v x y z h1 a b h2).1 h3.symm
    · exact absurd (a.trans b) (not_lt.2 e.le)
    · -- x < z < y
      rw [show evenOrder x y z = false by simp [evenOrder, a, not_lt.2 b.le, e]] at h3
      have hn := (inc u v x z y h1 e b jxzy).not.1 (by
        rw [show tripleNo x z y = tripleNo x y z by unfold tripleNo; congr 1; ring, ← h3]; simp)
      exact hs.resolve_right hn
    · -- z < x < y
      rw [show evenOrder x y z = true by simp [evenOrder, a, not_lt.2 b.le, not_lt.2 e.le]] at h3
      refine rot ((inc u v z x y h1 e a jzxy).1 ?_)
      rw [show tripleNo z x y = tripleNo x y z by unfold tripleNo; congr 1; ring, ← h3]
    · -- y < x < z
      rw [show evenOrder x y z = false by simp [evenOrder, not_lt.2 a.le, b, e]] at h3
      have hn := (inc u v y x z h1 a e jyxz).not.1 (by
        rw [show tripleNo y x z = tripleNo x y z by unfold tripleNo; congr 1; ring, ← h3]; simp)
      exact hs.resolve_right fun h => hn (rot (rot h))
    · -- y < z < x
      rw [show evenOrder x y z = true by simp [evenOrder, not_lt.2 a.le, b, not_lt.2 e.le]] at h3
      refine rot (rot ((inc u v y z x h1 b e jyzx).1 ?_))
      rw [show tripleNo y z x = tripleNo x y z by unfold tripleNo; congr 1; ring, ← h3]
    · exact absurd (b.trans a) (not_lt.2 e.le)
    · -- z < y < x
      rw [show evenOrder x y z = false by simp [evenOrder, not_lt.2 a.le, not_lt.2 b.le, not_lt.2 e.le]] at h3
      have hn := (inc u v z y x h1 b a jzyx).not.1 (by
        rw [show tripleNo z y x = tripleNo x y z by unfold tripleNo; congr 1; ring, ← h3]; simp)
      exact hs.resolve_right fun h => hn (rot h)
  intro u v x y z h1 h2
  rcases lt_or_gt_of_ne (h1.ne (a₁ := 0) (a₂ := 1) (by decide)) with h | h
  · exact ord u v x y z h h1 h2
  · refine swp (ord v u x y z h ?_ h2)
    have := h1.comp (Equiv.swap (0 : Fin 5) 1).injective
    convert this using 1
    ext i; fin_cases i <;> rfl

/-- **The affine setting with five labels is impossible.** -/
theorem no_five_setting {F : Fin 5 → Fin 5 → V →ᵃ[ℝ] ℝ} {c : Fin 5 → Fin 5 → ℝ}
    {p : Fin 5 → Fin 5 → V} : ¬ Setting F c p := by
  intro S
  obtain ⟨m, hm, hT⟩ := S.exists_pattern
  have h := List.all_eq_true.1 patterns m (List.mem_range.2 hm)
  obtain ⟨⟨a, b, c', d, e⟩, hs, h⟩ := List.any_eq_true.1 h
  have hd := mem_fives hs
  have hinj := injective_of_distinct5 hd
  have S' := S.relabel (permOf _ hinj)
  -- a pattern bit gives the signs, for the new names
  have tr : ∀ i j k l n : Fin 5, Function.Injective ![i, j, k, l, n] →
      pat m (![a, b, c', d, e] k) (![a, b, c', d, e] l) (![a, b, c', d, e] n) = true →
      Tri (fun X Y => F (permOf _ hinj X) (permOf _ hinj Y))
        (fun X Y => p (permOf _ hinj X) (permOf _ hinj Y)) i j k l n := by
    intro i j k l n h1 h2
    refine hT (![a, b, c', d, e] i) (![a, b, c', d, e] j) _ _ _ ?_ h2
    have := hinj.comp h1
    convert this using 1
    ext t; fin_cases t <;> rfl
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [patOne, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact S'.step_one (tr 0 3 4 1 2 (by decide) h1) (tr 0 1 4 2 3 (by decide) h2)
      (tr 0 2 4 3 1 (by decide) h3) (tr 1 2 4 0 3 (by decide) h4)
  · simp only [patThree, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact S'.step_three (tr 0 1 4 3 2 (by decide) h1) (tr 0 2 4 3 1 (by decide) h2)
      (tr 0 3 2 1 4 (by decide) h3) (tr 0 4 2 1 3 (by decide) h4) (tr 1 3 0 4 2 (by decide) h5)
      (tr 2 3 1 0 4 (by decide) h6)

/-! ## From bodies to the setting -/

/-- The affine function `x ↦ N·p - N·x`. -/
def planeFn (N p : V) : V →ᵃ[ℝ] ℝ where
  toFun x := N ⬝ᵥ p - N ⬝ᵥ x
  linear :=
    { toFun := fun x => -(N ⬝ᵥ x)
      map_add' := fun x y => by rw [dotProduct_add]; ring
      map_smul' := fun t x => by rw [dotProduct_smul]; simp }
  map_vadd' := fun x v => by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_add]; ring

theorem planeFn_apply (N p x : V) : planeFn N p x = N ⬝ᵥ p - N ⬝ᵥ x := rfl

theorem mem_disc {N p : V} {r : ℝ} (hr : 0 < r) : p ∈ disc N p r := by
  refine ⟨rfl, ?_⟩
  simp only [sub_self, dotProduct_zero]
  positivity

/-- A plane that supports a set with interior points and touches a disc of its boundary plane at the
centre is that boundary plane. -/
theorem parallel_of_disc {X : Set V} {N p M q : V} {r : ℝ} (hN : N ≠ 0) (hr : 0 < r)
    (hd : disc N p r ⊆ X) (hNX : ∀ x ∈ X, N ⬝ᵥ x ≤ N ⬝ᵥ p) (hMX : ∀ x ∈ X, M ⬝ᵥ x ≤ M ⬝ᵥ q)
    (hpq : M ⬝ᵥ p = M ⬝ᵥ q) (hM : M ≠ 0) (hint : (interior X).Nonempty) :
    ∃ t : ℝ, t > 0 ∧ M = t • N := by
  have h1 : ∀ u : V, N ⬝ᵥ u = 0 → M ⬝ᵥ u ≤ 0 := by
    intro u hu
    have hk : 0 ≤ u ⬝ᵥ u := by rw [dot3]; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
    have hs : 0 < r / (u ⬝ᵥ u + 1) := div_pos hr (by linarith)
    have hm : p + (r / (u ⬝ᵥ u + 1)) • u ∈ disc N p r := by
      refine ⟨by rw [dotProduct_add, dotProduct_smul, hu, smul_zero, add_zero], ?_⟩
      rw [add_sub_cancel_left, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have h2 : r / (u ⬝ᵥ u + 1) * (r / (u ⬝ᵥ u + 1) * u ⬝ᵥ u) =
          r ^ 2 * (u ⬝ᵥ u / (u ⬝ᵥ u + 1) ^ 2) := by
        have : u ⬝ᵥ u + 1 ≠ 0 := by linarith
        field_simp
      rw [h2]
      have h3 : u ⬝ᵥ u / (u ⬝ᵥ u + 1) ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith
      nlinarith [mul_lt_mul_of_pos_left h3 (pow_pos hr 2)]
    have h4 := hMX _ (hd hm)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hpq] at h4
    by_contra h5
    nlinarith [mul_pos hs (not_le.1 h5)]
  have hNN := dot_self_pos hN
  set t := M ⬝ᵥ N / N ⬝ᵥ N with ht
  have hu : N ⬝ᵥ (M - t • N) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ht, dotProduct_comm N M]; field_simp; ring
  have h2 : M ⬝ᵥ (M - t • N) = 0 := by
    refine le_antisymm (h1 _ hu) ?_
    have := h1 (-(M - t • N)) (by rw [dotProduct_neg, hu, neg_zero])
    rw [dotProduct_neg] at this; linarith
  have h3 : (M - t • N) ⬝ᵥ (M - t • N) = 0 := by
    rw [sub_dotProduct, h2, smul_dotProduct, hu, smul_zero, sub_zero]
  have h4 : M = t • N := by
    by_contra h
    exact (dot_self_pos (sub_ne_zero.2 h)).ne' h3
  refine ⟨t, ?_, h4⟩
  obtain ⟨x, hx⟩ := hint
  have h5 := interior_lt hN hNX hx
  have h6 := hMX x (interior_subset hx)
  rw [← hpq, h4, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h6
  have h7 : t ≠ 0 := by rintro h; rw [h, zero_smul] at h4; exact hM h4
  by_contra h8
  have h9 : t < 0 := lt_of_le_of_ne (not_lt.1 h8) h7
  nlinarith [mul_pos_of_neg_of_neg h9 (sub_neg.2 h5)]

/-- The plane through `p` with normal `N` separates `X` from `Y`, `N` points out of `X`, and `p` is
the centre of a disc of the plane in both. -/
structure Sep (X Y : Set V) (N p : V) : Prop where
  ne : N ≠ 0
  left : ∀ x ∈ X, N ⬝ᵥ x ≤ N ⬝ᵥ p
  right : ∀ x ∈ Y, N ⬝ᵥ p ≤ N ⬝ᵥ x
  disc : ∃ r > 0, disc N p r ⊆ X ∩ Y

theorem Sep.flip {X Y : Set V} {N p : V} (h : Sep X Y N p) : Sep Y X (-N) p where
  ne := neg_ne_zero.2 h.ne
  left := fun x hx => by
    have := h.right x hx
    rw [neg_dotProduct, neg_dotProduct]; linarith
  right := fun x hx => by
    have := h.left x hx
    rw [neg_dotProduct, neg_dotProduct]; linarith
  disc := by
    obtain ⟨r, hr, h1⟩ := h.disc
    exact ⟨r, hr, by rwa [disc_neg, inter_comm]⟩

/-- Two bodies with a common disc have only one separating plane. -/
theorem Sep.unique {X Y : Set V} {N p M q : V} (h : Sep X Y N p) (h' : Sep X Y M q)
    (hint : (interior X).Nonempty) : ∃ t : ℝ, t > 0 ∧ M = t • N ∧ M ⬝ᵥ q = t * (N ⬝ᵥ p) := by
  obtain ⟨r, hr, hd⟩ := h.disc
  have hp := hd (mem_disc hr)
  have e : M ⬝ᵥ p = M ⬝ᵥ q := le_antisymm (h'.left p hp.1) (h'.right p hp.2)
  obtain ⟨t, ht, hM⟩ := parallel_of_disc h.ne hr (hd.trans inter_subset_left) h.left h'.left e h'.ne hint
  exact ⟨t, ht, hM, by rw [← e, hM, smul_dotProduct, smul_eq_mul]⟩

theorem list_ne_nil_of_span {ι : Type*} {L : List (Contact ι)}
    (h : Submodule.span ℝ {N : V | ∃ c ∈ L, c.N = N} = ⊤) : L ≠ [] := by
  rintro rfl
  have : {N : V | ∃ c ∈ ([] : List (Contact ι)), c.N = N} = ∅ := by ext; simp
  rw [this, Submodule.span_empty] at h
  exact bot_ne_top h

/-- Spanning normals with a positive relation have more than three directions. -/
theorem not_three_directions {ι : Type*} {L : List (Contact ι)} (hw : ∀ c ∈ L, 0 < c.w)
    (hs : (L.map fun c => c.w • c.N).sum = 0)
    (hspan : Submodule.span ℝ {N : V | ∃ c ∈ L, c.N = N} = ⊤) (n : Fin 3 → V)
    (hn : ∀ c ∈ L, ∃ i, ∃ t : ℝ, t > 0 ∧ c.N = t • n i) : False := by
  have h1 : ⊤ ≤ Submodule.span ℝ (Set.range n) := by
    rw [← hspan, Submodule.span_le]
    rintro N ⟨c, hc, rfl⟩
    obtain ⟨i, t, -, h⟩ := hn c hc
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 : LinearIndependent ℝ n :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h1 (by simp)
  let b := Module.Basis.mk h2 h1
  let l : V →ₗ[ℝ] ℝ := b.constr ℝ fun _ => (1 : ℝ)
  have hl : ∀ i, l (n i) = 1 := by
    intro i
    have := b.constr_basis ℝ (fun _ => (1 : ℝ)) i
    rwa [show b i = n i from Module.Basis.mk_apply h2 h1 i] at this
  have h3 : (L.map fun c => c.w * l c.N).sum = 0 := by
    have h4 : ∀ M : List (Contact ι), (M.map fun c => c.w * l c.N).sum =
        l (M.map fun c => c.w • c.N).sum := by
      intro M
      induction M with
      | nil => simp
      | cons a m ih => simp [ih]
    rw [h4, hs, map_zero]
  refine absurd h3 (List.sum_pos _ ?_ (by simpa using list_ne_nil_of_span hspan)).ne'
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, t, ht, h⟩ := hn c hc
  rw [h, map_smul, hl, smul_eq_mul, mul_one]
  exact mul_pos (hw c hc) ht

theorem sum_work {ι : Type*} (M : List (Contact ι)) (x : V) :
    (M.map fun c => c.w * (c.N ⬝ᵥ c.p - c.N ⬝ᵥ x)).sum =
      (M.map fun c => c.w * (c.N ⬝ᵥ c.p)).sum - (M.map fun c => c.w • c.N).sum ⬝ᵥ x := by
  induction M with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring

/-- The contacts of a list, collected by the second body. -/
theorem collect (G : Fin 5 → V → ℝ) (M : List (Contact (Fin 5)))
    (h : ∀ c ∈ M, ∃ t : ℝ, t > 0 ∧ ∀ x, c.w * (c.N ⬝ᵥ c.p - c.N ⬝ᵥ x) = t * G c.b x) :
    ∃ e : Fin 5 → ℝ, (∀ Y, 0 ≤ e Y) ∧ (∀ c ∈ M, 0 < e c.b) ∧
      ∀ x, (M.map fun c => c.w * (c.N ⬝ᵥ c.p - c.N ⬝ᵥ x)).sum = ∑ Y, e Y * G Y x := by
  induction M with
  | nil => exact ⟨0, fun _ => le_rfl, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨e, h1, h2, h3⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    obtain ⟨t, ht, ha⟩ := h a (List.mem_cons_self ..)
    refine ⟨fun Y => e Y + if Y = a.b then t else 0, fun Y => ?_, fun c hc => ?_, fun x => ?_⟩
    · have := h1 Y
      show 0 ≤ e Y + if Y = a.b then t else 0
      split_ifs <;> linarith
    · show 0 < e c.b + if c.b = a.b then t else 0
      rcases List.mem_cons.1 hc with rfl | hc
      · simp only [ite_true]; linarith [h1 c.b]
      · have := h2 c hc
        split_ifs <;> linarith
    · simp only [List.map_cons, List.sum_cons, h3, ha, add_mul, Finset.sum_add_distrib, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

theorem others : ∀ X Y : Fin 5, X ≠ Y → ∃ a b c : Fin 5, ∀ Z, Z ≠ X → Z ≠ Y → Z = a ∨ Z = b ∨ Z = c := by
  decide +kernel

/-- Five sets with interior points never all have a force balance as single bodies. Neither convexity
nor compactness is used; the contacts themselves separate the sets. -/
theorem no_five_balanced_sets (B : Fin 5 → Set V) (hint : ∀ i, (interior (B i)).Nonempty) :
    ¬ ∀ X, HasForceBalance B {X} := by
  intro H
  choose L hL hsum hspan using H
  -- the contacts of the list of `X`
  have sepL : ∀ X, ∀ c ∈ L X, Sep (B X) (B c.b) c.N c.p ∧ c.b ≠ X := by
    intro X c hc
    have hv := hL X c hc
    have ha : c.a = X := hv.a_mem
    refine ⟨⟨hv.normal_ne, ?_, hv.b_side, ?_⟩, hv.b_notMem⟩
    · have := hv.a_side; rwa [ha] at this
    · have := hv.disc_subset; rwa [ha] at this
  have hw : ∀ X, ∀ c ∈ L X, 0 < c.w := fun X c hc => (hL X c hc).weight_pos
  -- one direction for each neighbour
  have dir : ∀ X Y, ∃ n : V, ∀ c ∈ L X, c.b = Y → ∃ t : ℝ, t > 0 ∧ c.N = t • n := by
    intro X Y
    by_cases h : ∃ c0 ∈ L X, c0.b = Y
    · obtain ⟨c0, h0, hb⟩ := h
      refine ⟨c0.N, fun c hc hcb => ?_⟩
      have h1 := (sepL X c0 h0).1
      have h2 := (sepL X c hc).1
      rw [hb] at h1; rw [hcb] at h2
      obtain ⟨t, ht, h3, -⟩ := h1.unique h2 (hint X)
      exact ⟨t, ht, h3⟩
    · exact ⟨0, fun c hc hcb => absurd ⟨c, hc, hcb⟩ h⟩
  -- every pair carries a contact
  have has : ∀ X Y, X ≠ Y → ∃ c ∈ L X, c.b = Y := by
    intro X Y hXY
    by_contra hno
    obtain ⟨a, b, c, habc⟩ := others X Y hXY
    choose n hn using dir X
    refine not_three_directions (hw X) (hsum X) (hspan X) ![n a, n b, n c] fun d hd => ?_
    obtain ⟨t, ht, h1⟩ := hn d.b d hd rfl
    rcases habc d.b (sepL X d hd).2 (fun h => hno ⟨d, hd, h⟩) with h | h | h
    · exact ⟨0, t, ht, by rw [h1, h]; rfl⟩
    · exact ⟨1, t, ht, by rw [h1, h]; rfl⟩
    · exact ⟨2, t, ht, by rw [h1, h]; rfl⟩
  -- one plane and one mark for each pair
  choose k hkL hkb using has
  let K : Fin 5 → Fin 5 → V × V := fun X Y =>
    if h : X < Y then ((k X Y h.ne).N, (k X Y h.ne).p) else
      if h : Y < X then (-(k Y X h.ne).N, (k Y X h.ne).p) else (0, 0)
  have Kanti : ∀ X Y, K Y X = (-(K X Y).1, (K X Y).2) := by
    intro X Y
    rcases lt_trichotomy X Y with h | h | h
    · simp only [K, dite_eq_left h, dite_eq_right (lt_asymm h)]
    · subst h; simp [K]
    · simp only [K, dite_eq_left h, dite_eq_right (lt_asymm h), neg_neg]
  have Ksep : ∀ X Y, X ≠ Y → Sep (B X) (B Y) (K X Y).1 (K X Y).2 := by
    have h0 : ∀ X Y, X < Y → Sep (B X) (B Y) (K X Y).1 (K X Y).2 := by
      intro X Y h
      have h1 := (sepL X _ (hkL X Y h.ne)).1
      rw [hkb X Y h.ne] at h1
      simpa only [K, dite_eq_left h] using h1
    intro X Y h
    rcases lt_or_gt_of_ne h with h | h
    · exact h0 X Y h
    · rw [Kanti Y X]; exact (h0 Y X h).flip
  let F : Fin 5 → Fin 5 → V →ᵃ[ℝ] ℝ := fun X Y => planeFn (K X Y).1 (K X Y).2
  have hF : ∀ X Y x, F X Y x = (K X Y).1 ⬝ᵥ (K X Y).2 - (K X Y).1 ⬝ᵥ x := fun X Y x => rfl
  -- contacts are multiples of the chosen planes
  have mult : ∀ X, ∀ c ∈ L X, ∃ t : ℝ, t > 0 ∧ c.N = t • (K X c.b).1 ∧
      c.N ⬝ᵥ c.p = t * ((K X c.b).1 ⬝ᵥ (K X c.b).2) := fun X c hc =>
    (Ksep X c.b (sepL X c hc).2.symm).unique (sepL X c hc).1 (hint X)
  have coef : ∀ X, ∃ e : Fin 5 → ℝ, (∀ Y, X ≠ Y → 0 < e Y) ∧ ∀ x, ∑ Y, e Y * F X Y x = 1 := by
    intro X
    obtain ⟨e, h1, h2, h3⟩ := collect (fun Y x => F X Y x) (L X) (by
      intro c hc
      obtain ⟨t, ht, h4, h5⟩ := mult X c hc
      refine ⟨c.w * t, mul_pos (hw X c hc) ht, fun x => ?_⟩
      rw [h5, h4, hF, smul_dotProduct, smul_eq_mul]; ring)
    set C := ((L X).map fun c => c.w * (c.N ⬝ᵥ c.p)).sum with hC
    have h4 : ∀ x, ∑ Y, e Y * F X Y x = C := by
      intro x
      rw [← h3, sum_work, hsum X, zero_dotProduct, sub_zero]
    have hCpos : 0 < C := by
      obtain ⟨x, hx⟩ := hint X
      rw [← h4 x, ← h3]
      refine List.sum_pos _ ?_ (by simpa using list_ne_nil_of_span (hspan X))
      intro y hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      have h5 := (sepL X c hc).1
      exact mul_pos (hw X c hc) (sub_pos.2 (interior_lt h5.ne h5.left hx))
    refine ⟨fun Y => e Y / C, fun Y hY => div_pos ?_ hCpos, fun x => ?_⟩
    · have := h2 _ (hkL X Y hY)
      rwa [hkb X Y hY] at this
    · have : ∀ Y, e Y / C * F X Y x = e Y * F X Y x / C := fun Y => by ring
      simp only [this]
      rw [← Finset.sum_div, h4, div_self hCpos.ne']
  choose e he hone using coef
  refine no_five_setting (F := F) (c := e) (p := fun X Y => (K X Y).2)
    ⟨fun X Y x => ?_, he, hone, fun X Y => ?_, fun X Y _ => ?_, fun X Y Z h1 h2 h3 => ?_⟩
  · rw [hF, hF, Kanti X Y]
    simp only [neg_dotProduct]; ring
  · rw [Kanti Y X]
  · rw [hF, sub_self]
  · -- a mark is strictly inside the planes of the other pairs
    obtain ⟨r, hr, hd⟩ := (Ksep X Y h1).disc
    have hp := (hd (mem_disc hr)).1
    have hle := (Ksep X Z h2).left _ hp
    rw [hF]
    refine sub_pos.2 (lt_of_le_of_ne hle fun heq => ?_)
    obtain ⟨m, hm, hpar⟩ := parallel_of_disc (Ksep X Y h1).ne hr (hd.trans inter_subset_left)
      (Ksep X Y h1).left (Ksep X Z h2).left heq (Ksep X Z h2).ne (hint X)
    obtain ⟨a, b, c, habc⟩ := others X Z h2
    refine not_three_directions (hw X) (hsum X) (hspan X) ![(K X a).1, (K X b).1, (K X c).1]
      fun d hd' => ?_
    -- a contact with `Z` has the direction of `Y`
    obtain ⟨W, hW1, hW2, t, ht, hWt⟩ : ∃ W, W ≠ X ∧ W ≠ Z ∧ ∃ t : ℝ, t > 0 ∧ d.N = t • (K X W).1 := by
      obtain ⟨t, ht, h4, -⟩ := mult X d hd'
      by_cases hdZ : d.b = Z
      · refine ⟨Y, h1.symm, h3, t * m, mul_pos ht hm, ?_⟩
        rw [h4, hdZ, hpar, smul_smul]
      · exact ⟨d.b, (sepL X d hd').2, hdZ, t, ht, h4⟩
    rcases habc W hW1 hW2 with h | h | h
    · exact ⟨0, t, ht, by rw [hWt, h]; rfl⟩
    · exact ⟨1, t, ht, by rw [hWt, h]; rfl⟩
    · exact ⟨2, t, ht, by rw [hWt, h]; rfl⟩

/-- **Among five bodies some single body has no force balance.** -/
theorem no_five_balanced (B : Fin 5 → Set V) (hB : IsConfiguration B) :
    ¬ ∀ X, HasForceBalance B {X} :=
  no_five_balanced_sets B fun i => (hB.body i).interior_nonempty

/-- **Five bodies never form a lock.** -/
theorem no_five_lock (B : Fin 5 → Set V) : ¬ IsLock B := by
  rintro ⟨hB, hS⟩
  refine no_five_balanced B hB fun X => ?_
  have hc : ({X}ᶜ : Set (Fin 5)).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne X
    exact ⟨j, by simpa using hj⟩
  obtain ⟨L, h1, h2, -, h4⟩ := hS {X} (singleton_nonempty X) hc
  exact ⟨L, h1, h2, h4⟩

end GF96

#print axioms GF96.no_five_setting
#print axioms GF96.no_five_balanced_sets
#print axioms GF96.no_five_balanced
#print axioms GF96.no_five_lock
