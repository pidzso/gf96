import Mathlib

/-!
# Four touching pairs across every split

A certificate uses at least four pairs of bodies. So in a lock at least four pairs of touching bodies cross
every split, a lock has at least five bodies, and a lock of n bodies has at least 2 n pairs of touching bodies.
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

/-! ## Four touching pairs across every split -/

/-- **A certificate uses at least four pairs of bodies.** In a configuration, a split with a certificate
is crossed by at least four pairs of bodies that have a common point: there is a set `P` of at least four
pairs `(a, b)` with `a` in the group, `b` outside it and `B a ∩ B b` not empty. -/
theorem four_pairs_cross {ι : Type*} {B : ι → Set V} (hB : IsConfiguration B) {S : Set ι}
    (h : HasCertificate B S) :
    ∃ P : Finset (ι × ι), 4 ≤ P.card ∧ ∀ π ∈ P, π.1 ∈ S ∧ π.2 ∉ S ∧ (B π.1 ∩ B π.2).Nonempty := by
  classical
  obtain ⟨L, hL, hsum, -, hspan⟩ := h
  refine ⟨(L.map fun c => (c.a, c.b)).toFinset, ?_, ?_⟩
  · by_contra hcard
    have hcard3 : (L.map fun c => (c.a, c.b)).toFinset.card ≤ 3 := by omega
    -- one contact for every pair
    have hrep : ∀ π ∈ (L.map fun c => (c.a, c.b)).toFinset, ∃ c ∈ L, (c.a, c.b) = π := by
      intro π hπ
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hπ)
      exact ⟨c, hc, rfl⟩
    choose rep hrepL hrepπ using hrep
    -- the normals of these contacts: at most three vectors
    have hT : ((L.map fun c => (c.a, c.b)).toFinset.attach.image fun π => (rep π.1 π.2).N).card ≤ 3 :=
      Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hcard3)
    refine not_three_directions (fun c hc => (hL c hc).weight_pos) hsum hspan
      (fun i : Fin 3 => ((L.map fun c => (c.a, c.b)).toFinset.attach.image
        fun π => (rep π.1 π.2).N).toList.getD i.val 0) fun c hc => ?_
    have hπ : (c.a, c.b) ∈ (L.map fun c => (c.a, c.b)).toFinset :=
      List.mem_toFinset.2 (List.mem_map.2 ⟨c, hc, rfl⟩)
    have hv := hL c hc
    have hv' := hL _ (hrepL _ hπ)
    have hab := hrepπ _ hπ
    have ha : (rep _ hπ).a = c.a := (Prod.mk.inj hab).1
    have hb : (rep _ hπ).b = c.b := (Prod.mk.inj hab).2
    have key : ∀ d : Contact ι, d.Valid B S → d.a = c.a → d.b = c.b → Sep (B c.a) (B c.b) d.N d.p := by
      intro d hd h1 h2
      have h3 : Sep (B d.a) (B d.b) d.N d.p := ⟨hd.normal_ne, hd.a_side, hd.b_side, hd.disc_subset⟩
      rwa [h1, h2] at h3
    have s1 : Sep (B c.a) (B c.b) (rep _ hπ).N (rep _ hπ).p := key _ hv' ha hb
    have s2 : Sep (B c.a) (B c.b) c.N c.p := ⟨hv.normal_ne, hv.a_side, hv.b_side, hv.disc_subset⟩
    obtain ⟨t, ht, hM, -⟩ := s1.unique s2 (hB.body c.a).interior_nonempty
    have hmem : (rep _ hπ).N ∈ ((L.map fun c => (c.a, c.b)).toFinset.attach.image
        fun π => (rep π.1 π.2).N).toList :=
      Finset.mem_toList.2 (Finset.mem_image.2 ⟨⟨_, hπ⟩, Finset.mem_attach _ _, rfl⟩)
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmem
    have hi' := hi
    rw [Finset.length_toList] at hi'
    refine ⟨⟨i, by omega⟩, t, ht, ?_⟩
    rw [hM]
    show t • (rep _ hπ).N = t • (List.getD _ i 0)
    rw [List.getD_eq_getElem _ _ hi, hget]
  · intro π hπ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hπ)
    have hv := hL c hc
    obtain ⟨r, hr, hd⟩ := hv.disc_subset
    exact ⟨hv.a_mem, hv.b_notMem, c.p, hd (mem_disc hr)⟩

/-- **In a lock at least four pairs of touching bodies cross every split.** -/
theorem lock_four_pairs {ι : Type*} {B : ι → Set V} (h : IsLock B) {S : Set ι} (h1 : S.Nonempty)
    (h2 : Sᶜ.Nonempty) :
    ∃ P : Finset (ι × ι), 4 ≤ P.card ∧ ∀ π ∈ P, π.1 ∈ S ∧ π.2 ∉ S ∧ (B π.1 ∩ B π.2).Nonempty :=
  four_pairs_cross h.1 (h.2 S h1 h2)

/-- Every body of a lock of at least two bodies touches at least four others. -/
theorem lock_four_neighbours {ι : Type*} {B : ι → Set V} (h : IsLock B) (i : ι) (hi : ∃ j, j ≠ i) :
    ∃ N : Finset ι, 4 ≤ N.card ∧ ∀ j ∈ N, j ≠ i ∧ (B i ∩ B j).Nonempty := by
  classical
  obtain ⟨j0, hj0⟩ := hi
  obtain ⟨P, hP, hPp⟩ := lock_four_pairs h (Set.singleton_nonempty i)
    ⟨j0, Set.mem_compl_singleton_iff.2 hj0⟩
  have hfst : ∀ π ∈ P, π.1 = i := fun π hπ => Set.mem_singleton_iff.1 (hPp π hπ).1
  refine ⟨P.image Prod.snd, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hP
    · intro π hπ ρ hρ hsnd
      exact Prod.ext ((hfst π hπ).trans (hfst ρ hρ).symm) hsnd
  · intro j hj
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨-, h2, h3⟩ := hPp π hπ
    rw [hfst π hπ] at h3
    exact ⟨fun h4 => h2 (Set.mem_singleton_iff.2 h4), h3⟩

/-- **A lock has at least five bodies.** -/
theorem lock_card_ge_five {n : ℕ} {B : Fin n → Set V} (h : IsLock B) (hn : 2 ≤ n) : 5 ≤ n := by
  classical
  obtain ⟨N, hN, hNp⟩ := lock_four_neighbours h ⟨0, by omega⟩
    ⟨⟨1, by omega⟩, fun h4 => absurd (congrArg Fin.val h4) (by simp)⟩
  have h1 : N ⊆ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ :=
    fun j hj => Finset.mem_erase.2 ⟨(hNp j hj).1, Finset.mem_univ _⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- **A lock of `n` bodies has at least `2 n` pairs of touching bodies.** The pairs are counted once,
as pairs `(i, j)` with `i < j`. -/
theorem lock_two_n_pairs {n : ℕ} {B : Fin n → Set V} (h : IsLock B) (hn : 2 ≤ n) :
    ∃ P : Finset (Fin n × Fin n), 2 * n ≤ P.card ∧ ∀ π ∈ P, π.1 < π.2 ∧ (B π.1 ∩ B π.2).Nonempty := by
  classical
  have hne : ∀ i : Fin n, ∃ j, j ≠ i := by
    intro i
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h4 => by have h5 : 1 = i.val := congrArg Fin.val h4; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h4 => hi (congrArg Fin.val h4).symm⟩
  choose N hN hNp using fun i => lock_four_neighbours h i (hne i)
  -- all ordered pairs of different touching bodies
  let T : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun π => π.1 ≠ π.2 ∧ (B π.1 ∩ B π.2).Nonempty
  have hT : ∀ π, π ∈ T ↔ π.1 ≠ π.2 ∧ (B π.1 ∩ B π.2).Nonempty := fun π => by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfib : ∀ i : Fin n, 4 ≤ (T.filter fun π => π.1 = i).card := by
    intro i
    refine (hN i).trans ?_
    have e1 : ((N i).image fun j => (i, j)).card = (N i).card :=
      Finset.card_image_of_injective _ fun x y hxy => (Prod.mk.inj hxy).2
    rw [← e1]
    refine Finset.card_le_card fun π hπ => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hπ
    exact Finset.mem_filter.2 ⟨(hT _).2 ⟨(hNp i j hj).1.symm, (hNp i j hj).2⟩, rfl⟩
  have hcount : 4 * n ≤ T.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    calc 4 * n = ∑ _i : Fin n, 4 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hfib i
  refine ⟨T.filter fun π => π.1 < π.2, ?_, fun π hπ => ?_⟩
  · have hcover : T ⊆ (T.filter fun π => π.1 < π.2) ∪ (T.filter fun π => π.1 < π.2).image Prod.swap := by
      intro π hπ
      rcases lt_or_gt_of_ne ((hT π).1 hπ).1 with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hπ, h1⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨π.swap, Finset.mem_filter.2 ⟨?_, h1⟩,
          Prod.swap_swap π⟩)
        refine (hT _).2 ⟨((hT π).1 hπ).1.symm, ?_⟩
        have := ((hT π).1 hπ).2
        rwa [Set.inter_comm] at this
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 : ((T.filter fun π => π.1 < π.2).image Prod.swap).card ≤ (T.filter fun π => π.1 < π.2).card :=
      Finset.card_image_le
    omega
  · have h1 := Finset.mem_filter.1 hπ
    exact ⟨h1.2, ((hT π).1 h1.1).2⟩

end GF96

#print axioms GF96.four_pairs_cross
#print axioms GF96.lock_four_pairs
#print axioms GF96.lock_four_neighbours
#print axioms GF96.lock_card_ge_five
#print axioms GF96.lock_two_n_pairs
