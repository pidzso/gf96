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
