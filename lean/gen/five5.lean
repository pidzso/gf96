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
