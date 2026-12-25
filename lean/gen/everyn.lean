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

theorem slice_rows_depth_check : sliceRowsD.all (fun r => r.check planes9 9 2) = true := by decide +kernel

theorem slice_corners_check : [sliceCorner00, sliceCorner01, sliceCorner10, sliceCorner11].all
    (fun t => innerCheck (planes9.getD 1 []) t) = true := by decide +kernel

/-- **The nine-body lock with body 1 cut, together with `m` slabs of thickness `e` of the part cut off,
forms a lock of `9 + m` bodies whenever `e > 0` and `m e ≤ 65/256`.** -/
theorem lock_nine_depth {e : ℝ} (he : 0 < e) {m : ℕ} (hme : m * e ≤ 65 / 256) :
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
  have hrowD : ∀ r ∈ sliceRowsD, (r.toContact planes9 8).Valid (bodies planes9 9)
      {i | Nat.testBit 2 i = true} := fun r hr =>
    (Row.valid_of_check (List.all_eq_true.1 slice_rows_depth_check r hr)).2
  have hd0 := hrowD sliceRowD0 (by simp [sliceRowsD])
  have hd1 := hrowD sliceRowD1 (by simp [sliceRowsD])
  have hd2 := hrowD sliceRowD2 (by simp [sliceRowsD])
  have hpt0 : ptOf sliceRow0.w sliceRow0.x sliceRow0.y sliceRow0.z - (65 / 256 : ℝ) • (SLICEV0 : V) =
      ptOf sliceRowD0.w sliceRowD0.x sliceRowD0.y sliceRowD0.z := by
    ext i; fin_cases i <;> simp [ptOf, sliceRow0, sliceRowD0] <;> norm_num
  have hpt1 : ptOf sliceRow1.w sliceRow1.x sliceRow1.y sliceRow1.z - (65 / 256 : ℝ) • (SLICEV1 : V) =
      ptOf sliceRowD1.w sliceRowD1.x sliceRowD1.y sliceRowD1.z := by
    ext i; fin_cases i <;> simp [ptOf, sliceRow1, sliceRowD1] <;> norm_num
  have hpt2 : ptOf sliceRow2.w sliceRow2.x sliceRow2.y sliceRow2.z - (65 / 256 : ℝ) • (SLICEV2 : V) =
      ptOf sliceRowD2.w sliceRowD2.x sliceRowD2.y sliceRowD2.z := by
    ext i; fin_cases i <;> simp [ptOf, sliceRow2, sliceRowD2] <;> norm_num
  have hcor : ∀ t ∈ [sliceCorner00, sliceCorner01, sliceCorner10, sliceCorner11],
      ptOf t.1 t.2.1 t.2.2.1 t.2.2.2 ∈ interior (bodies planes9 9 1) := fun t ht =>
    interior_of_innerCheck (List.all_eq_true.1 slice_corners_check t ht)
  refine slices_corners (k := 1) lock9_cut isBody_uncut (F := ![45, -357, -428]) (h := 65) ?_ ?_
    (i := ![4, 6, 8])
    (n := ![-(sliceRow0.plane planes9).vec, -(sliceRow1.plane planes9).vec, -(sliceRow2.plane planes9).vec])
    (Q := ![ptOf sliceRow0.w sliceRow0.x sliceRow0.y sliceRow0.z,
      ptOf sliceRow1.w sliceRow1.x sliceRow1.y sliceRow1.z,
      ptOf sliceRow2.w sliceRow2.x sliceRow2.y sliceRow2.z])
    (v := ![SLICEV0, SLICEV1, SLICEV2])
    (w := ![SLICEW0, SLICEW1, SLICEW2]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (s0 := 65 / 256) (by norm_num) ?_ ?_
    (c := ![![ptOf sliceCorner00.1 sliceCorner00.2.1 sliceCorner00.2.2.1 sliceCorner00.2.2.2,
        ptOf sliceCorner01.1 sliceCorner01.2.1 sliceCorner01.2.2.1 sliceCorner01.2.2.2],
      ![ptOf sliceCorner10.1 sliceCorner10.2.1 sliceCorner10.2.2.1 sliceCorner10.2.2.2,
        ptOf sliceCorner11.1 sliceCorner11.2.1 sliceCorner11.2.2.1 sliceCorner11.2.2.2]])
    ?_ ?_ ?_ ?_ ?_ he hme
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
    rw [dot3]
    fin_cases j <;> simp [ptOf, sliceRow0, sliceRow1, sliceRow2] <;> norm_num
  · intro j
    rw [e0, e1, e2, dot3]
    fin_cases j <;> simp [HS.vec] <;> norm_num
  · intro j
    rw [dot3]
    fin_cases j <;> simp <;> norm_num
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
    fin_cases j
    · obtain ⟨r, hr, h⟩ := hd0.disc_subset
      refine ⟨r, hr, ?_⟩
      change disc (-(sliceRowD0.plane planes9).vec)
        (ptOf sliceRow0.w sliceRow0.x sliceRow0.y sliceRow0.z - (65 / 256 : ℝ) • (SLICEV0 : V)) r ⊆ _
      rw [disc_neg, hpt0]; exact h
    · obtain ⟨r, hr, h⟩ := hd1.disc_subset
      refine ⟨r, hr, ?_⟩
      change disc (-(sliceRowD1.plane planes9).vec)
        (ptOf sliceRow1.w sliceRow1.x sliceRow1.y sliceRow1.z - (65 / 256 : ℝ) • (SLICEV1 : V)) r ⊆ _
      rw [disc_neg, hpt1]; exact h
    · obtain ⟨r, hr, h⟩ := hd2.disc_subset
      refine ⟨r, hr, ?_⟩
      change disc (-(sliceRowD2.plane planes9).vec)
        (ptOf sliceRow2.w sliceRow2.x sliceRow2.y sliceRow2.z - (65 / 256 : ℝ) • (SLICEV2 : V)) r ⊆ _
      rw [disc_neg, hpt2]; exact h
  · intro a b
    fin_cases a <;> fin_cases b
    · exact hcor sliceCorner00 (by simp)
    · exact hcor sliceCorner01 (by simp)
    · exact hcor sliceCorner10 (by simp)
    · exact hcor sliceCorner11 (by simp)
  · intro a
    rw [dot3]
    fin_cases a <;> simp [ptOf, sliceCorner00, sliceCorner10] <;> norm_num
  · intro a
    rw [dot3]
    fin_cases a <;> simp [ptOf, sliceCorner01, sliceCorner11] <;> norm_num
  · intro b
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [e0, e1, e2]
    simp only [cross_apply]
    ext i
    fin_cases b <;> fin_cases i <;>
      simp [ptOf, sliceCorner00, sliceCorner01, sliceRow0, sliceRow1, sliceRow2, HS.vec] <;> norm_num
  · intro b
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hpt0, hpt1, hpt2, e0, e1, e2]
    simp only [cross_apply]
    ext i
    fin_cases b <;> fin_cases i <;>
      simp [ptOf, sliceCorner10, sliceCorner11, sliceRowD0, sliceRowD1, sliceRowD2, HS.vec] <;> norm_num

/-- **Proposition 4.4(ii) with its depth.** For every `m ≥ 1` the nine bodies with body 1 cut, together
with the `m` slabs of equal thickness into which the levels of `45 x - 357 y - 428 z` divide the part
`65 - 65/256 ≤ 45 x - 357 y - 428 z ≤ 65` of body 1, form a lock of `9 + m` bodies. -/
theorem lock_nine_slabs (m : ℕ) (hm : 0 < m) :
    IsLock (Sum.elim (bodies planes9c 9) fun j : Fin m =>
      slab (bodies planes9 9 1) ![45, -357, -428] 65 (65 / 256 / m) j) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine lock_nine_depth (div_pos (by norm_num) hm') (le_of_eq ?_)
  rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hm'.ne', mul_one]

/-- **For every number `m` the nine-body lock with body 1 cut, together with `m` slabs of the part cut
off, forms a lock of `9 + m` bodies**, for every small enough thickness of the slabs. -/
theorem lock_nine_add : ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → ∀ m : ℕ, m * e ≤ e0 →
    IsLock (Sum.elim (bodies planes9c 9) fun j : Fin m =>
      slab (bodies planes9 9 1) ![45, -357, -428] 65 e j) :=
  ⟨65 / 256, by norm_num, fun _ he _ hme => lock_nine_depth he hme⟩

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
