/-! ## A lock of every size from 8 on -/

/-- Renaming the bodies of a lock gives a lock. -/
theorem IsLock.reindex {ι κ : Type*} {B : ι → Set V} (h : IsLock B) (e : κ ≃ ι) : IsLock (B ∘ e) := by
  refine ⟨⟨fun i => h.1.body _, fun i j hij => h.1.disjoint _ _ (e.injective.ne hij)⟩, ?_⟩
  intro S h1 h2
  refine HasCertificate.map (B := B) (f := e.symm) (fun i => by simp) (h.2 _ ?_ ?_)
  · obtain ⟨x, hx⟩ := h1; exact ⟨e x, by simpa using hx⟩
  · obtain ⟨x, hx⟩ := h2; exact ⟨e x, by simpa using hx⟩

/-- The nine bodies with body 1 cut form a lock. -/
theorem lock9_cut : IsLock (bodies planes9c 9) :=
  isLock_of_checks (n := 8) (I := inner9) (C := certs9) (by decide +kernel) (by decide +kernel) splits9

/-- Body 1 before the cut is a body. -/
theorem isBody_uncut : IsBody (bodies planes9 9 1) := by
  have h1 : HasCertificate (bodies planes9 9) {i | Nat.testBit 2 i = true} :=
    hasCertificate_of_splitCheck (n := 8) (R := cert9_2) (by decide +kernel)
  have h2 : {i : Fin 9 | Nat.testBit 2 i = true} = {1} := by
    ext i
    change Nat.testBit 2 i = true ↔ i = 1
    revert i
    decide
  rw [h2] at h1
  exact ⟨convex_poly _, isCompact_of_certificate (isClosed_poly _) h1,
    ⟨_, interior_of_innerCheck (t := slicePoint) (by decide +kernel)⟩⟩

theorem uncut_pair_check : (List.range 9).all (fun i => pairCheck planes9 1 i) = true := by decide +kernel

theorem slice_rows_check : sliceRows.all (fun r => r.check planes9 9 2) = true := by decide +kernel

theorem slice_point_check : innerCheck (planes9.getD 1 []) slicePoint = true := by decide +kernel

/-- **For every number `m` the nine-body lock with body 1 cut, together with `m` slabs of the part cut
off, forms a lock of `9 + m` bodies**, for every small enough thickness of the slabs. -/
theorem lock_nine_add : ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → ∀ m : ℕ, m * e ≤ e0 →
    IsLock (Sum.elim (bodies planes9c 9) fun j : Fin m =>
      slab (bodies planes9 9 1) ![45, -357, -428] 65 e j) := by
  have hrow : ∀ r ∈ sliceRows, (r.toContact planes9 8).Valid (bodies planes9 9)
      {i | Nat.testBit 2 i = true} := fun r hr =>
    (Row.valid_of_check (List.all_eq_true.1 slice_rows_check r hr)).2
  have hr0 := hrow sliceRow0 (by simp [sliceRows])
  have hr1 := hrow sliceRow1 (by simp [sliceRows])
  have hr2 := hrow sliceRow2 (by simp [sliceRows])
  have hsame : ∀ i : Fin 9, i ≠ 1 → bodies planes9c 9 i = bodies planes9 9 i := by
    intro i hi
    fin_cases i <;> first | exact absurd rfl hi | rfl
  have e0 : sliceRow0.plane planes9 = SLICEPLANE0 := rfl
  have e1 : sliceRow1.plane planes9 = SLICEPLANE1 := rfl
  have e2 : sliceRow2.plane planes9 = SLICEPLANE2 := rfl
  refine slices (k := 1) lock9_cut isBody_uncut (F := ![45, -357, -428]) (h := 65) ?_ ?_
    (i := ![4, 6, 8])
    (n := ![-(sliceRow0.plane planes9).vec, -(sliceRow1.plane planes9).vec, -(sliceRow2.plane planes9).vec])
    (Q := ![ptOf sliceRow0.w sliceRow0.x sliceRow0.y sliceRow0.z,
      ptOf sliceRow1.w sliceRow1.x sliceRow1.y sliceRow1.z,
      ptOf sliceRow2.w sliceRow2.x sliceRow2.y sliceRow2.z])
    (w := ![SLICEW0, SLICEW1, SLICEW2]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (p := ptOf slicePoint.1 slicePoint.2.1 slicePoint.2.2.1 slicePoint.2.2.2) ?_ ?_ ?_
  · -- body 1 of the lock is the upper part of the uncut body
    ext x
    change (∀ s ∈ planes9.getD 1 [] ++ [(⟨-45, 357, 428, -65⟩ : HS)], s.vec ⬝ᵥ x ≤ (s.h : ℝ)) ↔
      (∀ s ∈ planes9.getD 1 [], s.vec ⬝ᵥ x ≤ (s.h : ℝ)) ∧ (65 : ℝ) ≤ ![45, -357, -428] ⬝ᵥ x
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
    refine and_congr Iff.rfl ?_
    rw [dot3, dot3]
    simp only [HS.vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    constructor <;> intro h <;> linarith
  · intro i hi
    rw [hsame i hi]
    exact disjoint_of_pairCheck (List.all_eq_true.1 uncut_pair_check i (List.mem_range.2 i.2)) (Ne.symm hi)
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank (top_le_iff.2 ?_) (by simp)
    have hv : ∀ s : HS, -s.vec = s.neg.vec := fun s => (HS.vec_neg s).symm
    rw [hv, hv, hv, e0, e1, e2]
    exact span_of_det (p := HS.neg SLICEPLANE0) (q := HS.neg SLICEPLANE1) (r := HS.neg SLICEPLANE2)
      ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ (by decide)
  · intro j; fin_cases j <;> simp
  · rw [Fin.sum_univ_three, e0, e1, e2]
    ext i; fin_cases i <;> simp [HS.vec] <;> norm_num
  · intro j x hx
    fin_cases j
    · have := hr0.a_side x hx
      change -(sliceRow0.plane planes9).vec ⬝ᵥ _ ≤ -(sliceRow0.plane planes9).vec ⬝ᵥ x
      rw [neg_dotProduct, neg_dotProduct]; exact neg_le_neg this
    · have := hr1.a_side x hx
      change -(sliceRow1.plane planes9).vec ⬝ᵥ _ ≤ -(sliceRow1.plane planes9).vec ⬝ᵥ x
      rw [neg_dotProduct, neg_dotProduct]; exact neg_le_neg this
    · have := hr2.a_side x hx
      change -(sliceRow2.plane planes9).vec ⬝ᵥ _ ≤ -(sliceRow2.plane planes9).vec ⬝ᵥ x
      rw [neg_dotProduct, neg_dotProduct]; exact neg_le_neg this
  · intro j x hx
    fin_cases j
    · have := hr0.b_side x hx
      change -(sliceRow0.plane planes9).vec ⬝ᵥ x ≤ -(sliceRow0.plane planes9).vec ⬝ᵥ _
      rw [neg_dotProduct, neg_dotProduct]; exact neg_le_neg this
    · have := hr1.b_side x hx
      change -(sliceRow1.plane planes9).vec ⬝ᵥ x ≤ -(sliceRow1.plane planes9).vec ⬝ᵥ _
      rw [neg_dotProduct, neg_dotProduct]; exact neg_le_neg this
    · have := hr2.b_side x hx
      change -(sliceRow2.plane planes9).vec ⬝ᵥ x ≤ -(sliceRow2.plane planes9).vec ⬝ᵥ _
      rw [neg_dotProduct, neg_dotProduct]; exact neg_le_neg this
  · intro j
    fin_cases j
    · obtain ⟨r, hr, h⟩ := hr0.disc_subset
      refine ⟨r, hr, ?_⟩
      change disc (-(sliceRow0.plane planes9).vec) _ r ⊆ _
      rw [disc_neg]; exact h
    · obtain ⟨r, hr, h⟩ := hr1.disc_subset
      refine ⟨r, hr, ?_⟩
      change disc (-(sliceRow1.plane planes9).vec) _ r ⊆ _
      rw [disc_neg]; exact h
    · obtain ⟨r, hr, h⟩ := hr2.disc_subset
      refine ⟨r, hr, ?_⟩
      change disc (-(sliceRow2.plane planes9).vec) _ r ⊆ _
      rw [disc_neg]; exact h
  · intro j
    rw [dot3]
    fin_cases j <;> simp [ptOf, sliceRow0, sliceRow1, sliceRow2] <;> norm_num
  · exact interior_of_innerCheck slice_point_check
  · rw [dot3]; simp [ptOf, slicePoint]; norm_num
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [e0, e1, e2]
    simp only [cross_apply]
    ext i
    fin_cases i <;> simp [ptOf, slicePoint, sliceRow0, sliceRow1, sliceRow2, HS.vec] <;> norm_num

/-- **For every `n ≥ 8` there is a lock of `n` convex bodies.** -/
theorem lock_every_n (n : ℕ) (hn : 8 ≤ n) : ∃ B : Fin n → Set V, IsLock B := by
  rcases hn.eq_or_lt with rfl | hn
  · exact ⟨_, lock8⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ n from hn)
    obtain ⟨e0, he0, h⟩ := lock_nine_add
    have hm : (0 : ℝ) < m + 1 := by positivity
    have h1 := h (e0 / (m + 1)) (div_pos he0 hm) m (by
      rw [mul_div_assoc', div_le_iff₀ hm]; nlinarith)
    exact ⟨_, h1.reindex finSumFinEquiv.symm⟩
