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
