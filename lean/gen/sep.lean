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
