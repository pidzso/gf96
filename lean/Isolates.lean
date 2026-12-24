import Mathlib

/-!
# A certificate isolates a group

First order: a split with a certificate has no first-order motion. Finite: near the identity no rigid
placement of the group except the identity keeps the interiors disjoint, and no continuous rigid motion starts.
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

/-! ## A certificate isolates a group -/

theorem dot_cross_rot (N u q : V) : N ⬝ᵥ (u ⨯₃ q) = u ⬝ᵥ (q ⨯₃ N) := by
  rw [dot3, dot3]; simp [cross_apply]; ring

theorem mem_disc {N p : V} {r : ℝ} (hr : 0 < r) : p ∈ disc N p r := by
  refine ⟨rfl, ?_⟩
  simp only [sub_self, dotProduct_zero]
  positivity

/-- A direction along the plane, taken small enough, stays in the disc. -/
theorem small_mem_disc {N p u : V} {r : ℝ} (hr : 0 < r) (hu : N ⬝ᵥ u = 0) :
    ∃ s : ℝ, 0 < s ∧ p + s • u ∈ disc N p r ∧ p + s • (-u) ∈ disc N p r := by
  have hk : 0 ≤ u ⬝ᵥ u := by
    rw [dot3]; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
  have h1 : u ⬝ᵥ u + 1 ≠ 0 := by linarith
  have h2 : r / (u ⬝ᵥ u + 1) * (r / (u ⬝ᵥ u + 1) * u ⬝ᵥ u) < r ^ 2 := by
    have h3 : r / (u ⬝ᵥ u + 1) * (r / (u ⬝ᵥ u + 1) * u ⬝ᵥ u) =
        r ^ 2 * (u ⬝ᵥ u / (u ⬝ᵥ u + 1) ^ 2) := by field_simp
    rw [h3]
    have h4 : u ⬝ᵥ u / (u ⬝ᵥ u + 1) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    nlinarith [mul_lt_mul_of_pos_left h4 (pow_pos hr 2)]
  refine ⟨r / (u ⬝ᵥ u + 1), div_pos hr (by linarith), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [dotProduct_add, dotProduct_smul, hu, smul_zero, add_zero]
  · rw [add_sub_cancel_left, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; exact h2
  · rw [dotProduct_add, dotProduct_smul, dotProduct_neg, hu, neg_zero, smul_zero, add_zero]
  · rw [add_sub_cancel_left, dotProduct_smul, smul_dotProduct, dotProduct_neg, neg_dotProduct,
      neg_neg, smul_eq_mul, smul_eq_mul]; exact h2

theorem list_sum_nonpos : ∀ L : List ℝ, (∀ x ∈ L, x ≤ 0) → L.sum ≤ 0
  | [], _ => by simp
  | a :: l, h => by
    rw [List.sum_cons]
    linarith [h a (List.mem_cons_self ..), list_sum_nonpos l fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem list_all_zero : ∀ L : List ℝ, (∀ x ∈ L, x ≤ 0) → L.sum = 0 → ∀ x ∈ L, x = 0
  | [], _, _ => by simp
  | a :: l, h, hs => by
    have ha := h a (List.mem_cons_self ..)
    have hl := list_sum_nonpos l fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [List.sum_cons] at hs
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · linarith
    · exact list_all_zero l (fun x hx => h x (List.mem_cons_of_mem a hx)) (by linarith) x hx

/-- The balance: a velocity field `v + u × q` that does not go through any contact plane on its disc is
zero. -/
theorem twist_eq_zero {ι : Type*} {L : List (Contact ι)} (hw : ∀ c ∈ L, 0 < c.w)
    (hf : (L.map fun c => c.w • c.N).sum = 0) (ht : (L.map fun c => c.w • (c.p ⨯₃ c.N)).sum = 0)
    (hspan : Submodule.span ℝ {N : V | ∃ c ∈ L, c.N = N} = ⊤) {v u : V}
    (h : ∀ c ∈ L, ∃ r > 0, ∀ q ∈ disc c.N c.p r, c.N ⬝ᵥ (v + u ⨯₃ q) ≤ 0) : v = 0 ∧ u = 0 := by
  have hsum : ∀ M : List (Contact ι), (M.map fun c => c.w * (c.N ⬝ᵥ (v + u ⨯₃ c.p))).sum =
      (M.map fun c => c.w • c.N).sum ⬝ᵥ v + u ⬝ᵥ (M.map fun c => c.w • (c.p ⨯₃ c.N)).sum := by
    intro M
    induction M with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
        add_dotProduct, dotProduct_add u, smul_dotProduct, dotProduct_smul, ← dot_cross_rot a.N u a.p,
        dotProduct_add a.N v, smul_eq_mul, smul_eq_mul]
      ring
  have h0 : ∀ c ∈ L, c.N ⬝ᵥ (v + u ⨯₃ c.p) = 0 := by
    intro c hc
    have h1 := list_all_zero (L.map fun c => c.w * (c.N ⬝ᵥ (v + u ⨯₃ c.p))) (by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      obtain ⟨r, hr, h2⟩ := h d hd
      exact mul_nonpos_of_nonneg_of_nonpos (hw d hd).le (h2 _ (mem_disc hr)))
      (by rw [hsum, hf, ht, zero_dotProduct, dotProduct_zero, add_zero]) _ (List.mem_map_of_mem hc)
    exact (mul_eq_zero.1 h1).resolve_left (hw c hc).ne'
  -- the axis is parallel to every normal
  have h1 : ∀ c ∈ L, c.N ⨯₃ u = 0 := by
    intro c hc
    obtain ⟨r, hr, h2⟩ := h c hc
    have hperp : c.N ⬝ᵥ (c.N ⨯₃ u) = 0 := by rw [dot3]; simp [cross_apply]; ring
    obtain ⟨s, hs, h3, h4⟩ := small_mem_disc (p := c.p) hr hperp
    have key : ∀ d : V, c.N ⬝ᵥ (v + u ⨯₃ (c.p + s • d)) = s * (d ⬝ᵥ (c.N ⨯₃ u)) := by
      intro d
      have h5 : c.N ⬝ᵥ (v + u ⨯₃ (c.p + s • d)) =
          c.N ⬝ᵥ (v + u ⨯₃ c.p) + s * (d ⬝ᵥ (c.N ⨯₃ u)) := by
        rw [dot3, dot3, dot3]; simp [cross_apply]; ring
      rw [h5, h0 c hc, zero_add]
    have h5 := h2 _ h3
    rw [key] at h5
    by_contra h7
    linarith [mul_pos hs (dot_self_pos h7)]
  have h2 : ∀ e : V, e ⨯₃ u = 0 := by
    intro e
    have he : e ∈ Submodule.span ℝ {N : V | ∃ c ∈ L, c.N = N} := hspan ▸ Submodule.mem_top
    induction he using Submodule.span_induction with
    | mem N hN => obtain ⟨c, hc, rfl⟩ := hN; exact h1 c hc
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul t x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  have hu : u = 0 := by
    have e0 := h2 ![1, 0, 0]
    have e1 := h2 ![0, 1, 0]
    have a2 := congrFun e0 1
    have a1 := congrFun e0 2
    have a0 := congrFun e1 2
    simp [cross_apply] at a0 a1 a2
    ext i; fin_cases i
    · exact a0
    · exact a1
    · exact a2
  refine ⟨?_, hu⟩
  have h3 : ∀ e : V, e ⬝ᵥ v = 0 := by
    intro e
    have he : e ∈ Submodule.span ℝ {N : V | ∃ c ∈ L, c.N = N} := hspan ▸ Submodule.mem_top
    induction he using Submodule.span_induction with
    | mem N hN =>
      obtain ⟨c, hc, rfl⟩ := hN
      have := h0 c hc
      rwa [hu, map_zero, LinearMap.zero_apply, add_zero] at this
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul t x _ hx => rw [smul_dotProduct, hx, smul_zero]
  by_contra hv
  exact (dot_self_pos hv).ne' (h3 v)

/-- A first-order motion of the group `S` against the others: a velocity field `v + u × q`, not zero.
Whenever a body `a` of `S` and a body `b` outside `S` share a disc of a plane that separates them, and `N`
is the normal of this plane out of `a`, the field does not point into `b` at any common point `q` of `a`
and `b`. The plane is given by `N` and the centre `p` of the disc. -/
def IsFirstOrderMotion {ι : Type*} (B : ι → Set V) (S : Set ι) (v u : V) : Prop :=
  ¬ (v = 0 ∧ u = 0) ∧ ∀ a ∈ S, ∀ b ∉ S, ∀ N p : V, N ≠ 0 →
    (∀ x ∈ B a, N ⬝ᵥ x ≤ N ⬝ᵥ p) → (∀ x ∈ B b, N ⬝ᵥ p ≤ N ⬝ᵥ x) →
    (∃ r > 0, disc N p r ⊆ B a ∩ B b) → ∀ q ∈ B a ∩ B b, N ⬝ᵥ (v + u ⨯₃ q) ≤ 0

/-- **First order: a split with a certificate has no first-order motion.** -/
theorem certificate_isolates_first_order {ι : Type*} {B : ι → Set V} {S : Set ι}
    (h : HasCertificate B S) (v u : V) : ¬ IsFirstOrderMotion B S v u := by
  rintro ⟨hne, hm⟩
  obtain ⟨L, hL, hf, ht, hs⟩ := h
  refine hne (twist_eq_zero (fun c hc => (hL c hc).weight_pos) hf ht hs fun c hc => ?_)
  have hv := hL c hc
  obtain ⟨r, hr, hd⟩ := hv.disc_subset
  exact ⟨r, hr, fun q hq => hm c.a hv.a_mem c.b hv.b_notMem c.N c.p hv.normal_ne hv.a_side hv.b_side
    hv.disc_subset q (hd hq)⟩

/-! ### Finite motions -/

/-- The placement `x ↦ R x + t`. -/
def move (R : Matrix (Fin 3) (Fin 3) ℝ) (t : V) (x : V) : V := R *ᵥ x + t

/-- The interiors of the moved bodies of `S` are disjoint from the interiors of the other bodies. -/
def NoOverlap {ι : Type*} (B : ι → Set V) (S : Set ι) (R : Matrix (Fin 3) (Fin 3) ℝ) (t : V) : Prop :=
  ∀ a ∈ S, ∀ b ∉ S, Disjoint (interior (move R t '' B a)) (interior (B b))

/-- Just across the plane of a contact, near a point of the disc, lie interior points of the
neighbour. -/
theorem half_ball {K : Set V} (hK : Convex ℝ K) (hint : (interior K).Nonempty) {N p q : V} {r : ℝ}
    (hN : N ≠ 0) (hside : ∀ x ∈ K, N ⬝ᵥ p ≤ N ⬝ᵥ x) (hd : disc N p r ⊆ K) (hq : q ∈ disc N p r) :
    ∀ᶠ y in nhds q, N ⬝ᵥ q < N ⬝ᵥ y → y ∈ interior K := by
  obtain ⟨z, hz⟩ := hint
  have hzN : N ⬝ᵥ q < N ⬝ᵥ z := by
    have := interior_lt (K := K) (N := -N) (h := -(N ⬝ᵥ p)) (neg_ne_zero.2 hN)
      (fun x hx => by rw [neg_dotProduct]; linarith [hside x hx]) hz
    rw [neg_dotProduct] at this
    rw [hq.1]; linarith
  have hD : N ⬝ᵥ z - N ⬝ᵥ q ≠ 0 := by linarith
  obtain ⟨s, hsd⟩ : ∃ s : V → ℝ, ∀ y, s y = (N ⬝ᵥ y - N ⬝ᵥ q) / (N ⬝ᵥ z - N ⬝ᵥ q) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : V → V, ∀ y, d y = (1 - s y)⁻¹ • (y - s y • z) := ⟨_, fun _ => rfl⟩
  have hsq : s q = 0 := by rw [hsd, sub_self, zero_div]
  have hsc : Continuous s := by
    rw [show s = fun y => (N ⬝ᵥ y - N ⬝ᵥ q) / (N ⬝ᵥ z - N ⬝ᵥ q) from funext hsd]
    exact ((continuous_dot N).sub continuous_const).div_const _
  have hdq : d q = q := by rw [hdd, hsq, sub_zero, inv_one, one_smul, zero_smul, sub_zero]
  have hdc : ContinuousAt d q := by
    rw [show d = fun y => (1 - s y)⁻¹ • (y - s y • z) from funext hdd]
    have c1 : ContinuousAt (fun y => (1 - s y)⁻¹) q :=
      (continuous_const.sub hsc).continuousAt.inv₀ (by change (1 : ℝ) - s q ≠ 0; rw [hsq, sub_zero]; exact one_ne_zero)
    have c2 : Continuous fun y => y - s y • z := continuous_id.sub (hsc.smul continuous_const)
    exact c1.smul c2.continuousAt
  have h1 : ∀ᶠ y in nhds q, (d y - p) ⬝ᵥ (d y - p) < r ^ 2 := by
    have hc : ContinuousAt (fun y => (d y - p) ⬝ᵥ (d y - p)) q := by
      have : Continuous fun x : V => (x - p) ⬝ᵥ (x - p) := by
        simp only [dot3, Pi.sub_apply]; fun_prop
      exact this.continuousAt.comp hdc
    refine hc.eventually_lt continuousAt_const ?_
    rw [hdq]; exact hq.2
  have h2 : ∀ᶠ y in nhds q, s y < 1 :=
    hsc.continuousAt.eventually_lt continuousAt_const (by rw [hsq]; norm_num)
  filter_upwards [h1, h2] with y h1 h2 hy
  have hs0 : 0 < s y := by rw [hsd]; exact div_pos (by linarith) (by linarith)
  have h3 : 1 - s y ≠ 0 := by linarith
  have hdK : d y ∈ K := by
    refine hd ⟨?_, h1⟩
    have h4 : s y * (N ⬝ᵥ z - N ⬝ᵥ q) = N ⬝ᵥ y - N ⬝ᵥ q := by rw [hsd]; field_simp
    rw [hdd, ← hq.1, dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp; linarith
  have h5 : y = (1 - s y) • d y + s y • z := by
    rw [hdd, smul_smul, mul_inv_cancel₀ h3, one_smul]; abel
  rw [h5]
  exact hK.combo_self_interior_mem_interior hdK hz (by linarith) hs0 (by ring)

theorem move_open {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (t : V) {U : Set V}
    (hU : IsOpen U) : IsOpen (move R t '' U) := by
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  have h : move R t '' U = (fun y => Rᵀ *ᵥ (y - t)) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change Rᵀ *ᵥ (R *ᵥ x + t - t) ∈ U
      rwa [add_sub_cancel_right, mulVec_mulVec, hR, one_mulVec]
    · intro hy
      refine ⟨_, hy, ?_⟩
      change R *ᵥ (Rᵀ *ᵥ (y - t)) + t = y
      rw [mulVec_mulVec, hR', one_mulVec, sub_add_cancel]
  rw [h]
  exact hU.preimage (by fun_prop)

/-- A placement without overlap that moves `q` by little does not move it across the plane. -/
theorem no_cross {ι : Type*} {B : ι → Set V} (hB : IsConfiguration B) {S : Set ι} {c : Contact ι}
    (hv : c.Valid B S) {r : ℝ} (hd : disc c.N c.p r ⊆ B c.a ∩ B c.b) {q : V}
    (hq : q ∈ disc c.N c.p r) : ∀ᶠ y in nhds q, ∀ R t, Rᵀ * R = 1 → move R t q = y →
      NoOverlap B S R t → c.N ⬝ᵥ y ≤ c.N ⬝ᵥ q := by
  filter_upwards [half_ball (hB.body c.b).convex (hB.body c.b).interior_nonempty hv.normal_ne hv.b_side
    (hd.trans inter_subset_right) hq] with y hy R t hR hRy hno
  by_contra hlt
  have h1 := hy (not_le.1 hlt)
  have hcont : Continuous (move R t) := by unfold move; fun_prop
  have h2 : q ∈ closure (interior (B c.a)) := by
    rw [(hB.body c.a).convex.closure_interior_eq_closure_of_nonempty_interior
      (hB.body c.a).interior_nonempty]
    exact subset_closure (hd hq).1
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 h2 _ (isOpen_interior.preimage hcont)
    (show q ∈ move R t ⁻¹' interior (B c.b) by rw [mem_preimage, hRy]; exact h1)
  refine Set.disjoint_left.1 (hno c.a hv.a_mem c.b hv.b_notMem) ?_ hx1
  exact interior_maximal (image_mono interior_subset) (move_open hR t isOpen_interior)
    (mem_image_of_mem _ hx2)

/-- A displacement: the entries of a matrix and a vector, with the maximum norm. -/
abbrev Displacement : Type := (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- **Finite motions: near the identity no rigid placement of the group `S` but the identity keeps the
interiors disjoint.** `R` runs over the orthogonal matrices, so rotations are included. -/
theorem certificate_isolates {ι : Type*} {B : ι → Set V} (hB : IsConfiguration B) {S : Set ι}
    (h : HasCertificate B S) : ∃ e : ℝ, 0 < e ∧ ∀ (R : Matrix (Fin 3) (Fin 3) ℝ) (t : V), Rᵀ * R = 1 →
      (∀ i j, |R i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| < e) → (∀ i, |t i| < e) →
      NoOverlap B S R t → R = 1 ∧ t = 0 := by
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ m : ℕ, ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (t : V), Rᵀ * R = 1 ∧
      (∀ i j, |R i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| < 1 / ((m : ℝ) + 1)) ∧
      (∀ i, |t i| < 1 / ((m : ℝ) + 1)) ∧ NoOverlap B S R t ∧ (R = 1 → t ≠ 0) :=
    fun m => hcon _ Nat.one_div_pos_of_nat
  choose R t hR hRe hte hno hne using hcon'
  -- the displacements, in a normed space
  let x : ℕ → Displacement := fun m => (fun i j => R m i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j, t m)
  have hx0 : ∀ m, x m ≠ 0 := by
    intro m h0
    have h1 : R m = 1 := by
      ext i j
      have := congrFun (congrFun (congrArg Prod.fst h0) i) j
      exact sub_eq_zero.1 this
    exact hne m h1 (congrArg Prod.snd h0)
  have hxn : ∀ m, 0 < ‖x m‖ := fun m => norm_pos_iff.2 (hx0 m)
  have hxe : ∀ m, ‖x m‖ ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    have hp : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hp]
      intro i
      rw [pi_norm_le_iff_of_nonneg hp]
      intro j
      rw [Real.norm_eq_abs]; exact (hRe m i j).le
    · rw [pi_norm_le_iff_of_nonneg hp]
      intro i
      rw [Real.norm_eq_abs]; exact (hte m i).le
  have hxlim : Filter.Tendsto (fun m => ‖x m‖) Filter.atTop (nhds 0) :=
    squeeze_zero (fun m => norm_nonneg _) hxe tendsto_one_div_add_atTop_nhds_zero_nat
  -- the directions, and a limit direction
  let y : ℕ → Displacement := fun m => ‖x m‖⁻¹ • x m
  have hy : ∀ m, y m ∈ Metric.sphere (0 : Displacement) 1 := by
    intro m
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hxn m).ne']
  obtain ⟨z, hz, f, hf, hlim⟩ := (isCompact_sphere (0 : Displacement) 1).tendsto_subseq hy
  have hxy : ∀ m, x m = ‖x m‖ • y m := fun m => by
    simp only [y]; rw [smul_smul, mul_inv_cancel₀ (hxn m).ne', one_smul]
  have hlim1 : ∀ i j, Filter.Tendsto (fun m => (y (f m)).1 i j) Filter.atTop (nhds (z.1 i j)) := by
    intro i j
    have hc : Continuous fun e : Displacement => e.1 i j := by fun_prop
    exact (hc.tendsto z).comp hlim
  have hlim2 : ∀ i, Filter.Tendsto (fun m => (y (f m)).2 i) Filter.atTop (nhds (z.2 i)) := by
    intro i
    have hc : Continuous fun e : Displacement => e.2 i := by fun_prop
    exact (hc.tendsto z).comp hlim
  have hnlim : Filter.Tendsto (fun m => ‖x (f m)‖) Filter.atTop (nhds 0) :=
    hxlim.comp hf.tendsto_atTop
  -- the limit of the rotation parts is skew
  have hskew : ∀ i j, z.1 i j + z.1 j i = 0 := by
    intro i j
    have h1 : ∀ m, (y m).1 i j + (y m).1 j i + ‖x m‖ * ∑ k, (y m).1 k i * (y m).1 k j = 0 := by
      intro m
      have h2 : ∀ a b, R m a b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b + ‖x m‖ * (y m).1 a b := by
        intro a b
        have := congrFun (congrFun (congrArg Prod.fst (hxy m)) a) b
        change R m a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b = ‖x m‖ * (y m).1 a b at this
        linarith
      have h3 := congrFun (congrFun (hR m) i) j
      rw [Matrix.mul_apply] at h3
      simp only [Matrix.transpose_apply, h2] at h3
      have f3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      have h4 : ‖x m‖ * ((y m).1 i j + (y m).1 j i + ‖x m‖ * ∑ k, (y m).1 k i * (y m).1 k j) = 0 := by
        rw [Fin.sum_univ_three] at h3 ⊢
        rcases f3 i with rfl | rfl | rfl <;> rcases f3 j with rfl | rfl | rfl <;>
          simp at h3 <;> linear_combination h3
      exact (mul_eq_zero.1 h4).resolve_left (hxn m).ne'
    have h5 : Filter.Tendsto (fun m => (y (f m)).1 i j + (y (f m)).1 j i +
        ‖x (f m)‖ * ∑ k, (y (f m)).1 k i * (y (f m)).1 k j) Filter.atTop
        (nhds (z.1 i j + z.1 j i + 0 * ∑ k, z.1 k i * z.1 k j)) :=
      ((hlim1 i j).add (hlim1 j i)).add
        (hnlim.mul (tendsto_finsetSum _ fun k _ => (hlim1 k i).mul (hlim1 k j)))
    simp only [h1, zero_mul, add_zero] at h5
    exact (tendsto_nhds_unique h5 tendsto_const_nhds)
  let u : V := ![z.1 2 1, z.1 0 2, z.1 1 0]
  have hA : ∀ q : V, (Matrix.of z.1) *ᵥ q = u ⨯₃ q := by
    intro q
    have a00 := hskew 0 0
    have a11 := hskew 1 1
    have a22 := hskew 2 2
    have a01 := hskew 0 1
    have a02 := hskew 0 2
    have a12 := hskew 1 2
    have b0 : z.1 0 0 = 0 := by linarith
    have b1 : z.1 1 1 = 0 := by linarith
    have b2 : z.1 2 2 = 0 := by linarith
    have b3 : z.1 0 1 = -z.1 1 0 := by linarith
    have b4 : z.1 2 0 = -z.1 0 2 := by linarith
    have b5 : z.1 1 2 = -z.1 2 1 := by linarith
    ext i
    rw [mulVec, dot3]
    fin_cases i <;> simp [u, cross_apply, b0, b1, b2, b3, b4, b5] <;> ring
  -- the limit direction is a velocity field that crosses no contact plane
  obtain ⟨L, hL, hfo, hto, hsp⟩ := h
  obtain ⟨hv0, hu0⟩ := twist_eq_zero (v := z.2) (u := u) (fun c hc => (hL c hc).weight_pos) hfo hto hsp (by
    intro c hc
    obtain ⟨r, hr, hd⟩ := (hL c hc).disc_subset
    refine ⟨r, hr, fun q hq => ?_⟩
    have hdisp : ∀ m, move (R m) (t m) q = q + ‖x m‖ • ((Matrix.of (y m).1) *ᵥ q + (y m).2) := by
      intro m
      have h1 := congrArg Prod.snd (hxy m)
      have h2 : R m = 1 + ‖x m‖ • Matrix.of (y m).1 := by
        ext a b
        have := congrFun (congrFun (congrArg Prod.fst (hxy m)) a) b
        change R m a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b = ‖x m‖ * (y m).1 a b at this
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; linarith
      change t m = ‖x m‖ • (y m).2 at h1
      unfold move
      rw [h1, h2, add_mulVec, one_mulVec, smul_mulVec, smul_add, add_assoc]
    have hvel : Filter.Tendsto (fun m => (Matrix.of (y (f m)).1) *ᵥ q + (y (f m)).2) Filter.atTop
        (nhds (z.2 + u ⨯₃ q)) := by
      rw [← hA q, add_comm]
      have hc : Continuous fun e : Displacement => (Matrix.of e.1) *ᵥ q + e.2 := by
        refine continuous_pi fun i => ?_
        simp only [Pi.add_apply, mulVec, dot3, Matrix.of_apply]; fun_prop
      exact (hc.tendsto z).comp hlim
    have hgo : Filter.Tendsto (fun m => move (R (f m)) (t (f m)) q) Filter.atTop (nhds q) := by
      have := (tendsto_const_nhds (x := q)).add (hnlim.smul hvel)
      simp only [zero_smul, add_zero] at this
      simpa only [hdisp] using this
    have hev := hgo.eventually (no_cross hB (hL c hc) hd hq)
    refine le_of_tendsto (((continuous_dot c.N).tendsto _).comp hvel) ?_
    filter_upwards [hev] with m hm
    have h3 := hm _ _ (hR (f m)) rfl (hno (f m))
    rw [hdisp, dotProduct_add, dotProduct_smul, smul_eq_mul] at h3
    change c.N ⬝ᵥ ((Matrix.of (y (f m)).1) *ᵥ q + (y (f m)).2) ≤ 0
    by_contra h4
    linarith [mul_pos (hxn (f m)) (not_le.1 h4)])
  -- so the limit direction is zero, but it has norm 1
  have hz0 : z = 0 := by
    refine Prod.ext ?_ hv0
    have u0 := congrFun hu0 0
    have u1 := congrFun hu0 1
    have u2 := congrFun hu0 2
    simp [u] at u0 u1 u2
    funext i j
    have a00 := hskew 0 0
    have a11 := hskew 1 1
    have a22 := hskew 2 2
    have a01 := hskew 0 1
    have a02 := hskew 0 2
    have a12 := hskew 1 2
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  rw [hz0] at hz
  simp at hz

/-- **No continuous motion.** If the group `S` moves rigidly and continuously from its place, without
overlap of interiors, then it does not move at all. -/
theorem no_continuous_motion {ι : Type*} {B : ι → Set V} (hB : IsConfiguration B) {S : Set ι}
    (h : HasCertificate B S) (R : unitInterval → Matrix (Fin 3) (Fin 3) ℝ) (t : unitInterval → V)
    (hRc : Continuous R) (htc : Continuous t) (hR : ∀ s, (R s)ᵀ * R s = 1) (hR0 : R 0 = 1)
    (ht0 : t 0 = 0) (hno : ∀ s, NoOverlap B S (R s) (t s)) : ∀ s, R s = 1 ∧ t s = 0 := by
  obtain ⟨e, he, h1⟩ := certificate_isolates hB h
  have hRij : ∀ i j, Continuous fun s => R s i j := fun i j => hRc.matrix_elem i j
  have hti : ∀ i, Continuous fun s => t s i := fun i => (continuous_apply i).comp htc
  have hset : {s | R s = 1 ∧ t s = 0} =
      {s | (∀ i j, |R s i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| < e) ∧ ∀ i, |t s i| < e} := by
    ext s
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨fun i j => ?_, fun i => ?_⟩
      · rw [h2, sub_self, abs_zero]; exact he
      · rw [h3, Pi.zero_apply, abs_zero]; exact he
    · rintro ⟨h2, h3⟩
      exact h1 _ _ (hR s) h2 h3 (hno s)
  have hclosed : IsClosed {s | R s = 1 ∧ t s = 0} :=
    (isClosed_eq hRc continuous_const).inter (isClosed_eq htc continuous_const)
  have hopen : IsOpen {s | R s = 1 ∧ t s = 0} := by
    rw [hset]
    have e1 : {s | (∀ i j, |R s i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| < e) ∧ ∀ i, |t s i| < e} =
        (⋂ i, ⋂ j, {s | |R s i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| < e}) ∩
          ⋂ i, {s | |t s i| < e} := by ext s; simp
    rw [e1]
    refine IsOpen.inter ?_ ?_
    · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_lt ((hRij i j).sub continuous_const).abs continuous_const
    · exact isOpen_iInter_of_finite fun i => isOpen_lt (hti i).abs continuous_const
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hR0, ht0⟩
  intro s
  have : s ∈ {s | R s = 1 ∧ t s = 0} := huniv ▸ mem_univ s
  exact this

end GF96

#print axioms GF96.certificate_isolates_first_order
#print axioms GF96.certificate_isolates
#print axioms GF96.no_continuous_motion
