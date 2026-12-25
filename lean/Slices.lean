import Mathlib

/-!
# Slices

From a lock with a suitable cut body, locks with any number of further bodies.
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

/-! ## Slices -/

/-- The slab of number `j` (from 0) below the level `h`, of thickness `e`, measured by `x ↦ F·x`. -/
def slab (K : Set V) (F : V) (h e : ℝ) (j : ℕ) : Set V :=
  {x | x ∈ K ∧ h - (j + 1) * e ≤ F ⬝ᵥ x ∧ F ⬝ᵥ x ≤ h - j * e}

/-- The upper part of `K`. -/
def upper (K : Set V) (F : V) (h : ℝ) : Set V := {x | x ∈ K ∧ h ≤ F ⬝ᵥ x}

theorem cross3 (a b : V) : a ⨯₃ b = ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0] := cross_apply a b

/-- A shift along the plane with normal `n` that raises the level by 1 and keeps the moment along `F`. -/
theorem exists_shift {F n : V} (hn : n ≠ 0) (hF : ∀ c : ℝ, F ≠ c • n) :
    ∃ v : V, n ⬝ᵥ v = 0 ∧ F ⬝ᵥ v = 1 ∧ F ⬝ᵥ (v ⨯₃ n) = 0 := by
  have hnn := dot_self_pos hn
  set c := F ⬝ᵥ n / n ⬝ᵥ n with hc
  have hc' : c * n ⬝ᵥ n = F ⬝ᵥ n := by rw [hc]; field_simp
  have hu : F - c • n ≠ 0 := sub_ne_zero.2 (hF c)
  have huu := dot_self_pos hu
  have h1 : n ⬝ᵥ (F - c • n) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hc', dotProduct_comm, sub_self]
  have h2 : F ⬝ᵥ (F - c • n) = (F - c • n) ⬝ᵥ (F - c • n) := by
    rw [sub_dotProduct (F) (c • n), smul_dotProduct, h1, smul_zero, sub_zero]
  have h3 : F ⬝ᵥ ((F - c • n) ⨯₃ n) = 0 := by
    rw [dot3, cross3]; simp; ring
  refine ⟨((F - c • n) ⬝ᵥ (F - c • n))⁻¹ • (F - c • n), ?_, ?_, ?_⟩
  · rw [dotProduct_smul, h1, smul_zero]
  · rw [dotProduct_smul, h2, smul_eq_mul, inv_mul_cancel₀ huu.ne']
  · rw [map_smul, LinearMap.smul_apply, dotProduct_smul, h3, smul_zero]

/-- The point with moment `M` against `F` at the level `l`. -/
noncomputable def lift (F M : V) (l : ℝ) : V := (F ⬝ᵥ F)⁻¹ • (F ⨯₃ M + l • F)

theorem lift_level {F : V} (hF : F ≠ 0) (M : V) (l : ℝ) : F ⬝ᵥ lift F M l = l := by
  have h := (dot_self_pos hF).ne'
  have h1 : F ⬝ᵥ (F ⨯₃ M) = 0 := by rw [dot3, cross3]; simp; ring
  rw [lift, dotProduct_smul, dotProduct_add, h1, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp; ring

theorem lift_cross {F M : V} (hF : F ≠ 0) (hM : F ⬝ᵥ M = 0) (l : ℝ) : lift F M l ⨯₃ F = M := by
  have h := (dot_self_pos hF).ne'
  have h1 : (F ⨯₃ M + l • F) ⨯₃ F = (F ⬝ᵥ F) • M - (F ⬝ᵥ M) • F := by
    simp only [cross3, dot3]
    ext i; fin_cases i <;> simp <;> ring
  rw [lift, map_smul, LinearMap.smul_apply, h1, hM, zero_smul, sub_zero, smul_smul,
    inv_mul_cancel₀ h, one_smul]

theorem lift_self {F : V} (hF : F ≠ 0) (p : V) : lift F (p ⨯₃ F) (F ⬝ᵥ p) = p := by
  have h := (dot_self_pos hF).ne'
  have h1 : F ⨯₃ (p ⨯₃ F) + (F ⬝ᵥ p) • F = (F ⬝ᵥ F) • p := by
    simp only [cross3, dot3]
    ext i; fin_cases i <;> simp <;> ring
  rw [lift, h1, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem continuous_cross_right (a : V) : Continuous fun x : V => a ⨯₃ x := by
  simp only [cross3]
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem continuous_cross_left (a : V) : Continuous fun x : V => x ⨯₃ a := by
  simp only [cross3]
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- The same contact with renamed bodies. -/
def Contact.map {ι κ : Type*} (f : ι → κ) (c : Contact ι) : Contact κ := ⟨f c.a, f c.b, c.N, c.p, c.w⟩

/-- A certificate stays one when bodies are added. -/
theorem HasCertificate.map {ι κ : Type*} {B : ι → Set V} {C : κ → Set V} {f : ι → κ}
    (hf : ∀ i, C (f i) = B i) {S : Set κ} (h : HasCertificate B (f ⁻¹' S)) : HasCertificate C S := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  refine ⟨L.map (Contact.map f), ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    have hv := h1 d hd
    exact ⟨hv.a_mem, hv.b_notMem, hv.normal_ne, hv.weight_pos,
      by simpa only [Contact.map, hf] using hv.a_side, by simpa only [Contact.map, hf] using hv.b_side,
      by simpa only [Contact.map, hf] using hv.disc_subset⟩
  · rw [List.map_map]; exact h2
  · rw [List.map_map]; exact h3
  · rw [← h4]
    congr 1
    ext N
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, List.mem_map_of_mem hd, rfl⟩

/-- A disc about a point between the centres of two discs of parallel planes in a convex set. -/
theorem disc_segment {C : Set V} (hC : Convex ℝ C) {N P0 P1 : V} {r0 r1 : ℝ} (hr0 : 0 < r0) (hr1 : 0 < r1)
    (h0 : disc N P0 r0 ⊆ C) (h1 : disc N P1 r1 ⊆ C) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    disc N ((1 - a) • P0 + a • P1) (min r0 r1) ⊆ C := by
  intro x hx
  have hx1 : N ⬝ᵥ x = N ⬝ᵥ ((1 - a) • P0 + a • P1) := hx.1
  have hx2 : (x - ((1 - a) • P0 + a • P1)) ⬝ᵥ (x - ((1 - a) • P0 + a • P1)) < min r0 r1 ^ 2 := hx.2
  have key : ∀ (Pi : V) (ri : ℝ), min r0 r1 ≤ ri → disc N Pi ri ⊆ C →
      Pi + (x - ((1 - a) • P0 + a • P1)) ∈ C := by
    intro Pi ri hri hd
    refine hd ⟨?_, ?_⟩
    · rw [dotProduct_add, dotProduct_sub, hx1]; ring
    · rw [add_sub_cancel_left]
      exact hx2.trans_le (pow_le_pow_left₀ (le_min hr0.le hr1.le) hri 2)
  have h2 := hC (key P0 r0 (min_le_left _ _) h0) (key P1 r1 (min_le_right _ _) h1) (sub_nonneg.2 ha1) ha0
    (by ring)
  convert h2 using 1
  module

/-- **Slices, with an explicit depth.** The hypotheses of `slices`, with the shifts `v j` along the
planes (`n j · v j = 0`, `F · v j = 1`) and a depth `s0` given: for `0 ≤ s ≤ s0` the points
`Q j - s v j` are centres of discs of the planes in `K` and in `B (i j)`, and for `0 ≤ s ≤ s0` and
`h - s0 ≤ l ≤ h` there is a point `P` in the interior of `K` at the level `l` with
`P × F = ∑ w j (Q j - s v j) × n j`. Then the bodies of the lock together with `m` slabs of thickness `e`
below the level `h` form a lock whenever `e > 0` and `m e ≤ s0`. -/
theorem slices_depth {ι : Type*} {B : ι → Set V} (hlock : IsLock B) {k : ι} {K : Set V} (hK : IsBody K)
    {F : V} {h : ℝ} (hcut : B k = upper K F h)
    (hdisj : ∀ i, i ≠ k → Disjoint (interior K) (interior (B i)))
    {i : Fin 3 → ι} {n Q v : Fin 3 → V} {w : Fin 3 → ℝ}
    (hn : LinearIndependent ℝ n) (hw : ∀ j, 0 < w j) (hF : ∑ j, w j • n j = F)
    (hsepK : ∀ j, ∀ x ∈ K, n j ⬝ᵥ Q j ≤ n j ⬝ᵥ x)
    (hsepB : ∀ j, ∀ x ∈ B (i j), n j ⬝ᵥ x ≤ n j ⬝ᵥ Q j)
    (hQ : ∀ j, F ⬝ᵥ Q j = h) (hv1 : ∀ j, n j ⬝ᵥ v j = 0) (hv2 : ∀ j, F ⬝ᵥ v j = 1) {s0 : ℝ}
    (hdisc : ∀ s, 0 ≤ s → s ≤ s0 → ∀ j, ∃ r > 0, disc (n j) (Q j - s • v j) r ⊆ K ∩ B (i j))
    (hp : ∀ s l, 0 ≤ s → s ≤ s0 → h - s0 ≤ l → l ≤ h →
      ∃ P ∈ interior K, F ⬝ᵥ P = l ∧ P ⨯₃ F = ∑ j, w j • ((Q j - s • v j) ⨯₃ n j))
    {e : ℝ} (he : 0 < e) {m : ℕ} (hme : m * e ≤ s0) :
    IsLock (Sum.elim B fun j : Fin m => slab K F h e j) := by
  have hn0 : ∀ j, n j ≠ 0 := fun j => hn.ne_zero j
  have hrel := Fintype.linearIndependent_iff.1 hn
  have hF0 : F ≠ 0 := by
    intro h0
    exact (hw 0).ne' (hrel w (hF.trans h0) 0)
  -- the marks of the slab whose side marks are lowered by `s`
  let q : ℝ → Fin 3 → V := fun s j => Q j - s • v j
  let M : ℝ → V := fun s => ∑ j, w j • (q s j ⨯₃ n j)
  have hqn : ∀ s j, n j ⬝ᵥ q s j = n j ⬝ᵥ Q j := fun s j => by
    simp only [q]; rw [dotProduct_sub, dotProduct_smul, hv1, smul_zero, sub_zero]
  have hqF : ∀ s j, F ⬝ᵥ q s j = h - s := fun s j => by
    simp only [q]; rw [dotProduct_sub, dotProduct_smul, hv2, hQ, smul_eq_mul, mul_one]
  have hlev : ∀ j : Fin m, ((j : ℕ) + 1 : ℝ) * e ≤ s0 := fun j =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast j.2) he.le).trans hme
  have hje : ∀ j : ℕ, (0 : ℝ) ≤ j * e := fun j => by positivity
  -- the slabs are bodies
  have hslab : ∀ j : Fin m, IsBody (slab K F h e j) := by
    intro j
    have hset : slab K F h e j = K ∩ ({x | (-F) ⬝ᵥ x ≤ -(h - (((j : ℕ) : ℝ) + 1) * e)} ∩
        {x | F ⬝ᵥ x ≤ h - ((j : ℕ) : ℝ) * e}) := by
      ext x
      simp only [slab, mem_ofPred_eq, mem_inter_iff, neg_dotProduct, neg_le_neg_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hset]; exact hK.convex.inter ((convex_half _ _).inter (convex_half _ _))
    · rw [hset]; exact hK.compact.inter_right ((isClosed_half _ _).inter (isClosed_half _ _))
    · obtain ⟨P0, h1, h2, -⟩ := hp 0 (h - (((j : ℕ) : ℝ) + 1 / 2) * e) le_rfl
        (by linarith [hje j, hlev j]) (by linarith [hlev j]) (by linarith [hje j])
      refine ⟨_, interior_maximal (t := interior K ∩ ({x | (-F) ⬝ᵥ x < -(h - (((j : ℕ) : ℝ) + 1) * e)} ∩
        {x | F ⬝ᵥ x < h - ((j : ℕ) : ℝ) * e})) ?_
        (isOpen_interior.inter ((isOpen_lt_half _ _).inter (isOpen_lt_half _ _))) ⟨h1, ?_, ?_⟩⟩
      · rw [hset]
        rintro x ⟨a, b, c⟩
        have b' : (-F) ⬝ᵥ x < -(h - (((j : ℕ) : ℝ) + 1) * e) := b
        have c' : F ⬝ᵥ x < h - ((j : ℕ) : ℝ) * e := c
        exact ⟨interior_subset a, b'.le, c'.le⟩
      · change (-F) ⬝ᵥ P0 < -(h - (((j : ℕ) : ℝ) + 1) * e)
        rw [neg_dotProduct, h2]; linarith
      · change F ⬝ᵥ P0 < h - ((j : ℕ) : ℝ) * e
        rw [h2]; linarith
  have hslabK : ∀ j : ℕ, slab K F h e j ⊆ K := fun j x hx => hx.1
  -- the whole is a configuration
  have hconf : IsConfiguration (Sum.elim B fun j : Fin m => slab K F h e j) := by
    have hmix : ∀ (a : ι) (j : Fin m), Disjoint (interior (B a)) (interior (slab K F h e j)) := by
      intro a j
      by_cases ha : a = k
      · rw [ha, hcut]
        refine (disjoint_interior (N := F) (h := h) hF0 (fun x hx => ?_) (fun x hx => ?_)).symm
        · linarith [hx.2.2, hje j]
        · exact hx.2
      · exact ((hdisj a ha).mono_left (interior_mono (hslabK j))).symm
    have hss : ∀ j l : ℕ, j < l → Disjoint (interior (slab K F h e l)) (interior (slab K F h e j)) := by
      intro j l hjl
      refine disjoint_interior (N := F) (h := h - (j + 1) * e) hF0 (fun x hx => ?_) (fun x hx => ?_)
      · have h1 : ((j : ℝ) + 1) * e ≤ l * e := mul_le_mul_of_nonneg_right (by exact_mod_cast hjl) he.le
        linarith [hx.2.2]
      · exact hx.2.1
    refine ⟨?_, ?_⟩
    · rintro (a | j)
      · exact hlock.1.body a
      · exact hslab j
    · rintro (a | j) (b | l) hne
      · exact hlock.1.disjoint a b fun h => hne (by rw [h])
      · exact hmix a l
      · exact (hmix b j).symm
      · have hne' : (j : ℕ) ≠ l := fun h => hne (by rw [Fin.ext h])
        rcases lt_or_gt_of_ne hne' with h1 | h1
        · exact (hss j l h1).symm
        · exact hss l j h1
  refine ⟨hconf, ?_⟩
  -- groups of slabs only: the certificate of the highest slab of the group
  have htop : ∀ S : Set (ι ⊕ Fin m), S.Nonempty → (∀ a, Sum.inl a ∉ S) →
      HasCertificate (Sum.elim B fun j : Fin m => slab K F h e j) S := by
    classical
    intro S hne hno
    have hex : ∃ t : ℕ, ∃ ht : t < m, (Sum.inr ⟨t, ht⟩ : ι ⊕ Fin m) ∈ S := by
      obtain ⟨a | j, hj⟩ := hne
      · exact absurd hj (hno a)
      · exact ⟨j, j.2, hj⟩
    obtain ⟨htm, htS⟩ := Nat.find_spec hex
    set t := Nat.find hex with ht
    -- the body above
    obtain ⟨ab, hab, habd⟩ : ∃ ab : ι ⊕ Fin m, ab ∉ S ∧
        (∀ x ∈ (Sum.elim B fun j : Fin m => slab K F h e j) ab, h - t * e ≤ F ⬝ᵥ x) ∧
        ∀ x ∈ K, F ⬝ᵥ x = h - t * e → x ∈ (Sum.elim B fun j : Fin m => slab K F h e j) ab := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · refine ⟨Sum.inl k, hno k, fun x hx => ?_, fun x hx hxF => ?_⟩
        · rw [Sum.elim_inl, hcut] at hx
          rw [h0]; simpa using hx.2
        · rw [Sum.elim_inl, hcut]
          rw [h0] at hxF
          exact ⟨hx, by simp [hxF]⟩
      · have h1 : t - 1 < m := by omega
        have h2 : ((t - 1 : ℕ) : ℝ) + 1 = t := by
          have : t - 1 + 1 = t := by omega
          exact_mod_cast this
        refine ⟨Sum.inr ⟨t - 1, h1⟩, fun h3 => ?_, fun x hx => ?_, fun x hx hxF => ?_⟩
        · exact Nat.find_min hex (show t - 1 < Nat.find hex by omega) ⟨h1, h3⟩
        · have := hx.2.1
          simp only [h2] at this; exact this
        · refine ⟨hx, ?_, ?_⟩
          · simp only [h2, hxF]; exact le_rfl
          · rw [hxF]; simp only
            have : ((t - 1 : ℕ) : ℝ) * e ≤ t * e := mul_le_mul_of_nonneg_right (by linarith) he.le
            linarith
    set s : ℝ := (t + 1 / 2) * e with hs
    have hte : (0 : ℝ) ≤ t * e := hje t
    have htl : ((t : ℝ) + 1) * e ≤ s0 := hlev ⟨t, htm⟩
    have hs0 : 0 ≤ s := by rw [hs]; linarith
    have hs1 : s ≤ s0 := by rw [hs]; linarith
    obtain ⟨P, hPK, hPF, hPM'⟩ := hp s (h - t * e) hs0 hs1 (by linarith) (by linarith)
    have hPM : P ⨯₃ F = M s := hPM'
    let side : Fin 3 → Contact (ι ⊕ Fin m) := fun j =>
      ⟨Sum.inr ⟨t, htm⟩, Sum.inl (i j), -(n j), q s j, w j⟩
    let topc : Contact (ι ⊕ Fin m) := ⟨Sum.inr ⟨t, htm⟩, ab, F, P, 1⟩
    have hside : ∀ j, (side j).Valid (Sum.elim B fun j : Fin m => slab K F h e j) S := by
      intro j
      refine ⟨htS, hno _, neg_ne_zero.2 (hn0 j), hw j, fun x hx => ?_, fun x hx => ?_, ?_⟩
      · change -(n j) ⬝ᵥ x ≤ -(n j) ⬝ᵥ q s j
        rw [neg_dotProduct, neg_dotProduct, hqn]
        linarith [hsepK j x (hslabK t hx)]
      · change -(n j) ⬝ᵥ q s j ≤ -(n j) ⬝ᵥ x
        rw [neg_dotProduct, neg_dotProduct, hqn]
        linarith [hsepB j x hx]
      · obtain ⟨r1, hr1, hd1⟩ := hdisc s hs0 hs1 j
        obtain ⟨r', hr', h1⟩ := exists_disc_subset (p := q s j)
          ((isOpen_lt_half (-F) (-(h - (t + 1) * e))).inter (isOpen_lt_half F (h - t * e)))
          ⟨by
            change (-F) ⬝ᵥ q s j < -(h - (t + 1) * e)
            rw [neg_dotProduct, hqF, hs]; linarith, by
            change F ⬝ᵥ q s j < h - t * e
            rw [hqF, hs]; linarith⟩ (n j)
        refine ⟨min r1 r', lt_min hr1 hr', ?_⟩
        change disc (-(n j)) (q s j) (min r1 r') ⊆ slab K F h e t ∩ B (i j)
        rw [disc_neg]
        intro x hx
        have h2 := hd1 (disc_mono (lt_min hr1 hr').le (min_le_left _ _) hx)
        obtain ⟨h3, h4⟩ := h1 (disc_mono (lt_min hr1 hr').le (min_le_right _ _) hx)
        have h3' : (-F) ⬝ᵥ x < -(h - (t + 1) * e) := h3
        have h4' : F ⬝ᵥ x < h - t * e := h4
        rw [neg_dotProduct] at h3'
        exact ⟨⟨h2.1, by linarith, h4'.le⟩, h2.2⟩
    have htopc : topc.Valid (Sum.elim B fun j : Fin m => slab K F h e j) S := by
      refine ⟨htS, hab, hF0, one_pos, fun x hx => ?_, fun x hx => ?_, ?_⟩
      · change F ⬝ᵥ x ≤ F ⬝ᵥ P
        rw [hPF]; exact hx.2.2
      · change F ⬝ᵥ P ≤ F ⬝ᵥ x
        rw [hPF]; exact habd.1 x hx
      · obtain ⟨r', hr', h1⟩ := exists_disc_subset isOpen_interior hPK F
        refine ⟨r', hr', fun x hx => ?_⟩
        have h2 := interior_subset (h1 hx)
        have h3 : F ⬝ᵥ x = h - t * e := hx.1.trans hPF
        refine ⟨⟨h2, ?_, h3.le⟩, habd.2 x h2 h3⟩
        change h - (t + 1) * e ≤ F ⬝ᵥ x
        rw [h3]; linarith
    refine ⟨[side 0, side 1, side 2, topc], ?_, ?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact hside 0
      · exact hside 1
      · exact hside 2
      · exact htopc
    · have h1 := hF
      rw [Fin.sum_univ_three] at h1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, side, topc, smul_neg,
        one_smul, ← h1]
      abel
    · have h1 : M s = w 0 • (q s 0 ⨯₃ n 0) + w 1 • (q s 1 ⨯₃ n 1) + w 2 • (q s 2 ⨯₃ n 2) :=
        Fin.sum_univ_three _
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, side, topc, map_neg, smul_neg,
        one_smul, hPM, h1]
      abel
    · have h1 : Submodule.span ℝ (Set.range n) = ⊤ :=
        hn.span_eq_top_of_card_eq_finrank' (by simp)
      rw [eq_top_iff, ← h1, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have h2 : -(n j) ∈ Submodule.span ℝ
          {N : V | ∃ c ∈ [side 0, side 1, side 2, topc], c.N = N} := by
        refine Submodule.subset_span ⟨side j, ?_, rfl⟩
        fin_cases j <;> simp
      simpa using Submodule.neg_mem _ h2
  intro S hS1 hS2
  by_cases h1 : ∀ a, Sum.inl a ∉ S
  · exact htop S hS1 h1
  by_cases h2 : ∀ a, (Sum.inl a : ι ⊕ Fin m) ∈ S
  · simpa using (htop Sᶜ hS2 fun a h3 => h3 (h2 a)).compl
  push Not at h1 h2
  exact HasCertificate.map (f := Sum.inl) (fun _ => rfl) (hlock.2 _ h1 h2)

/-- **Slices, checked at the corners.** As `slices_depth`, with the conditions for `0 ≤ s ≤ s0` and
`h - s0 ≤ l ≤ h` replaced by conditions at the ends: discs about `Q j` and about `Q j - s0 v j`, and four
points `c a b` in the interior of `K`, at the level `h` for `b = 0` and `h - s0` for `b = 1`, with
`c a b × F = ∑ w j (Q j - s v j) × n j` for `s = 0` (`a = 0`) and `s = s0` (`a = 1`). -/
theorem slices_corners {ι : Type*} {B : ι → Set V} (hlock : IsLock B) {k : ι} {K : Set V} (hK : IsBody K)
    {F : V} {h : ℝ} (hcut : B k = upper K F h)
    (hdisj : ∀ i, i ≠ k → Disjoint (interior K) (interior (B i)))
    {i : Fin 3 → ι} {n Q v : Fin 3 → V} {w : Fin 3 → ℝ}
    (hn : LinearIndependent ℝ n) (hw : ∀ j, 0 < w j) (hF : ∑ j, w j • n j = F)
    (hsepK : ∀ j, ∀ x ∈ K, n j ⬝ᵥ Q j ≤ n j ⬝ᵥ x)
    (hsepB : ∀ j, ∀ x ∈ B (i j), n j ⬝ᵥ x ≤ n j ⬝ᵥ Q j)
    (hQ : ∀ j, F ⬝ᵥ Q j = h) (hv1 : ∀ j, n j ⬝ᵥ v j = 0) (hv2 : ∀ j, F ⬝ᵥ v j = 1) {s0 : ℝ}
    (hs0 : 0 < s0)
    (hdisc0 : ∀ j, ∃ r > 0, disc (n j) (Q j) r ⊆ K ∩ B (i j))
    (hdisc1 : ∀ j, ∃ r > 0, disc (n j) (Q j - s0 • v j) r ⊆ K ∩ B (i j))
    {c : Fin 2 → Fin 2 → V} (hc : ∀ a b, c a b ∈ interior K)
    (hc0 : ∀ a, F ⬝ᵥ c a 0 = h) (hc1 : ∀ a, F ⬝ᵥ c a 1 = h - s0)
    (hm0 : ∀ b, c 0 b ⨯₃ F = ∑ j, w j • (Q j ⨯₃ n j))
    (hm1 : ∀ b, c 1 b ⨯₃ F = ∑ j, w j • ((Q j - s0 • v j) ⨯₃ n j))
    {e : ℝ} (he : 0 < e) {m : ℕ} (hme : m * e ≤ s0) :
    IsLock (Sum.elim B fun j : Fin m => slab K F h e j) := by
  have hpt : ∀ (s : ℝ) (j : Fin 3),
      Q j - s • v j = (1 - s / s0) • Q j + (s / s0) • (Q j - s0 • v j) := by
    intro s j
    have h1 : s / s0 * s0 = s := div_mul_cancel₀ s hs0.ne'
    rw [smul_sub, smul_smul, h1, sub_smul, one_smul]
    abel
  refine slices_depth hlock hK hcut hdisj hn hw hF hsepK hsepB hQ hv1 hv2 (s0 := s0) ?_ ?_ he hme
  · intro s h0 h1 j
    obtain ⟨r0, hr0, hd0⟩ := hdisc0 j
    obtain ⟨r1, hr1, hd1⟩ := hdisc1 j
    refine ⟨min r0 r1, lt_min hr0 hr1, ?_⟩
    rw [hpt s j]
    exact disc_segment (hK.convex.inter (hlock.1.body (i j)).convex) hr0 hr1 hd0 hd1
      (div_nonneg h0 hs0.le) ((div_le_one hs0).2 h1)
  · intro s l h0 h1 h2 h3
    have ha0 : 0 ≤ s / s0 := div_nonneg h0 hs0.le
    have ha1 : s / s0 ≤ 1 := (div_le_one hs0).2 h1
    have hb0 : 0 ≤ (h - l) / s0 := div_nonneg (by linarith) hs0.le
    have hb1 : (h - l) / s0 ≤ 1 := (div_le_one hs0).2 (by linarith)
    have hb : (h - l) / s0 * s0 = h - l := div_mul_cancel₀ _ hs0.ne'
    have hint := hK.convex.interior
    have hM : ∑ j, w j • ((Q j - s • v j) ⨯₃ n j) = (1 - s / s0) • ∑ j, w j • (Q j ⨯₃ n j) +
        (s / s0) • ∑ j, w j • ((Q j - s0 • v j) ⨯₃ n j) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpt s j]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
      module
    refine ⟨(1 - (h - l) / s0) • ((1 - s / s0) • c 0 0 + (s / s0) • c 1 0) +
      ((h - l) / s0) • ((1 - s / s0) • c 0 1 + (s / s0) • c 1 1), ?_, ?_, ?_⟩
    · exact hint (hint (hc 0 0) (hc 1 0) (sub_nonneg.2 ha1) ha0 (by ring))
        (hint (hc 0 1) (hc 1 1) (sub_nonneg.2 ha1) ha0 (by ring)) (sub_nonneg.2 hb1) hb0 (by ring)
    · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hc0, hc1]
      linear_combination (-1 : ℝ) * hb
    · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hm0, hm1]
      rw [hM]
      module

/-- **Slices.** `C = B` is a lock whose body `k` is the part `F·x ≥ h` of a body `K`, and the interior of
`K` is disjoint from those of the other bodies. Three bodies `B (i j)` have planes that separate them
from `K`, with independent normals `n j` pointing into `K`, weights `w j > 0` with `∑ w j n j = F`, points
`Q j` at the level `h` that are centres of discs of these planes in `K` and in `B (i j)`; and there is a
point `p` in the interior of `K` at the level `h` with `∑ w j Q j × n j = p × F`. Then all bodies of the
lock together with `m` slabs of thickness `e` below the level `h` form a lock, for every `m` and `e > 0`
with `m e ≤ e0`. -/
theorem slices {ι : Type*} {B : ι → Set V} (hlock : IsLock B) {k : ι} {K : Set V} (hK : IsBody K)
    {F : V} {h : ℝ} (hcut : B k = upper K F h)
    (hdisj : ∀ i, i ≠ k → Disjoint (interior K) (interior (B i)))
    {i : Fin 3 → ι} {n Q : Fin 3 → V} {w : Fin 3 → ℝ}
    (hn : LinearIndependent ℝ n) (hw : ∀ j, 0 < w j) (hF : ∑ j, w j • n j = F)
    (hsepK : ∀ j, ∀ x ∈ K, n j ⬝ᵥ Q j ≤ n j ⬝ᵥ x)
    (hsepB : ∀ j, ∀ x ∈ B (i j), n j ⬝ᵥ x ≤ n j ⬝ᵥ Q j)
    (hdisc : ∀ j, ∃ r > 0, disc (n j) (Q j) r ⊆ K ∩ B (i j)) (hQ : ∀ j, F ⬝ᵥ Q j = h)
    {p : V} (hp : p ∈ interior K) (hpF : F ⬝ᵥ p = h) (hmom : ∑ j, w j • (Q j ⨯₃ n j) = p ⨯₃ F) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → ∀ m : ℕ, m * e ≤ e0 →
      IsLock (Sum.elim B fun j : Fin m => slab K F h e j) := by
  have hn0 : ∀ j, n j ≠ 0 := fun j => hn.ne_zero j
  have hrel := Fintype.linearIndependent_iff.1 hn
  have hF0 : F ≠ 0 := by
    intro h0
    exact (hw 0).ne' (hrel w (hF.trans h0) 0)
  have hpar : ∀ j, ∀ c : ℝ, F ≠ c • n j := by
    intro j c hc
    obtain ⟨l, hl⟩ : ∃ l : Fin 3, l ≠ j := exists_ne j
    have h1 := hrel (fun t => w t - if t = j then c else 0) (by
      simp only [sub_smul, Finset.sum_sub_distrib, hF, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [hc, sub_self]) l
    rw [ite_eq_right hl, sub_zero] at h1
    exact (hw l).ne' h1
  choose v hv1 hv2 hv3 using fun j => exists_shift (hn0 j) (hpar j)
  -- the marks of the slab whose side marks are lowered by `s`
  let q : ℝ → Fin 3 → V := fun s j => Q j - s • v j
  let M : ℝ → V := fun s => ∑ j, w j • (q s j ⨯₃ n j)
  have hqc : ∀ j, Continuous fun s => q s j := fun j => by simp only [q]; fun_prop
  have hMc : Continuous M := by
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    exact ((continuous_cross_left (n j)).comp (hqc j)).const_smul (w j)
  have hFM : ∀ s, F ⬝ᵥ M s = 0 := by
    intro s
    have h1 : M s = p ⨯₃ F - s • ∑ j, w j • (v j ⨯₃ n j) := by
      simp only [M, q, ← hmom, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_sub, smul_comm]
    have h2 : F ⬝ᵥ (p ⨯₃ F) = 0 := by rw [dot3, cross3]; simp; ring
    rw [h1, dotProduct_sub, h2, dotProduct_smul, dotProduct_sum]
    simp [dotProduct_smul, hv3]
  have hM0 : M 0 = p ⨯₃ F := by simp only [M, q, zero_smul, sub_zero]; exact hmom
  have hqn : ∀ s j, n j ⬝ᵥ q s j = n j ⬝ᵥ Q j := fun s j => by
    simp only [q]; rw [dotProduct_sub, dotProduct_smul, hv1, smul_zero, sub_zero]
  choose r hr hd using hdisc
  -- a common range in which all marks stay good
  have hP : ∀ᶠ z : ℝ × ℝ in nhds (0, h), lift F (M z.1) z.2 ∈ interior K := by
    have hc : Continuous fun z : ℝ × ℝ => lift F (M z.1) z.2 := by
      unfold lift
      have c1 : Continuous fun z : ℝ × ℝ => F ⨯₃ M z.1 :=
        (continuous_cross_right F).comp (hMc.comp continuous_fst)
      have c2 : Continuous fun z : ℝ × ℝ => z.2 • F := continuous_snd.smul continuous_const
      exact (c1.add c2).const_smul ((F ⬝ᵥ F)⁻¹)
    refine hc.continuousAt.eventually_mem (isOpen_interior.mem_nhds ?_)
    change lift F (M 0) h ∈ interior K
    rw [hM0, ← hpF, lift_self hF0]; exact hp
  have hball : ∀ j, IsOpen {x : V | (x - Q j) ⬝ᵥ (x - Q j) < r j ^ 2} := fun j => by
    refine isOpen_lt ?_ continuous_const
    simp only [dot3, Pi.sub_apply]; fun_prop
  have hS : ∀ᶠ s : ℝ in nhds 0, ∀ j, (q s j - Q j) ⬝ᵥ (q s j - Q j) < r j ^ 2 := by
    rw [Filter.eventually_all]
    intro j
    refine (hqc j).continuousAt.eventually_mem ((hball j).mem_nhds ?_)
    simp only [q, zero_smul, sub_zero, mem_ofPred_eq, sub_self, dotProduct_zero]
    exact pow_pos (hr j) 2
  obtain ⟨d1, hd1, hP'⟩ := Metric.eventually_nhds_iff.1 hP
  obtain ⟨d2, hd2, hS'⟩ := Metric.eventually_nhds_iff.1 hS
  refine ⟨min d1 d2 / 2, half_pos (lt_min hd1 hd2), fun e he m hme => ?_⟩
  have good1 : ∀ s l : ℝ, 0 ≤ s → s < min d1 d2 → l ≤ h → h - l < min d1 d2 →
      lift F (M s) l ∈ interior K := by
    intro s l h0 h1 h2 h3
    refine hP' (y := (s, l)) ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg h0, abs_of_nonpos (by linarith)]
    exact max_lt (h1.trans_le (min_le_left _ _)) (by linarith [min_le_left d1 d2])
  have good2 : ∀ s : ℝ, 0 ≤ s → s < min d1 d2 → ∀ j, (q s j - Q j) ⬝ᵥ (q s j - Q j) < r j ^ 2 := by
    intro s h0 h1
    refine hS' (y := s) ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact h1.trans_le (min_le_right _ _)
  have hhalf : min d1 d2 / 2 < min d1 d2 := half_lt_self (lt_min hd1 hd2)
  refine slices_depth hlock hK hcut hdisj hn hw hF hsepK hsepB hQ hv1 hv2 (s0 := min d1 d2 / 2) ?_ ?_ he hme
  · intro s h0 h1 j
    obtain ⟨r', hr', h3⟩ := exists_disc_subset (hball j) (p := q s j) (good2 s h0 (by linarith) j) (n j)
    refine ⟨r', hr', fun x hx => hd j ⟨?_, h3 hx⟩⟩
    rw [hx.1]; exact hqn s j
  · intro s l h0 h1 h2 h3
    exact ⟨lift F (M s) l, good1 s l h0 (by linarith) h3 (by linarith), lift_level hF0 _ _,
      lift_cross hF0 (hFM s) _⟩

end GF96

#print axioms GF96.slices_depth
#print axioms GF96.slices_corners
#print axioms GF96.slices
