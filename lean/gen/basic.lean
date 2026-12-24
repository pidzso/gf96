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
