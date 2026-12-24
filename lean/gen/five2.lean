/-! ### The two sign patterns are impossible -/

section Steps

variable {F : Fin 5 → Fin 5 → V →ᵃ[ℝ] ℝ} {c : Fin 5 → Fin 5 → ℝ} {p : Fin 5 → Fin 5 → V}

theorem Setting.self (S : Setting F c p) (X : Fin 5) (x : V) : F X X x = 0 := by
  linarith [S.anti X X x]

/-- `F X Z` is negative at the point of `u, Z`. -/
theorem Setting.outer (S : Setting F c p) {X u Z : Fin 5} (h1 : X ≠ u) (h2 : X ≠ Z) (h3 : u ≠ Z) :
    F X Z (p u Z) < 0 := by
  have := S.inner Z u X h3.symm h2.symm h1.symm
  rw [S.symm Z u] at this
  rw [S.anti Z X]; linarith

theorem Setting.outer' (S : Setting F c p) {X u Z : Fin 5} (h1 : X ≠ u) (h2 : X ≠ Z) (h3 : u ≠ Z) :
    F X Z (p Z u) < 0 := by
  rw [S.symm]; exact S.outer h1 h2 h3

theorem Setting.neg_of_pos (S : Setting F c p) {X Y : Fin 5} {x : V} (h : 0 < F Y X x) :
    F X Y x < 0 := by
  rw [S.anti Y X]; linarith

theorem Setting.inner' (S : Setting F c p) {X Y Z : Fin 5} (h1 : X ≠ Y) (h2 : X ≠ Z) (h3 : Y ≠ Z) :
    0 < F X Z (p Y X) := by
  rw [S.symm]; exact S.inner _ _ _ h1 h2 h3

/-- If every anticone of one body contains a point, there is a contradiction. The body is 4; its
anticones of 0, 1, 2, 3 contain the points of the pairs 12, 03, 01, 02. -/
theorem Setting.step_one (S : Setting F c p) (h1 : Tri F p 0 3 4 1 2) (h2 : Tri F p 0 1 4 2 3)
    (h3 : Tri F p 0 2 4 3 1) (h4 : Tri F p 1 2 4 0 3) : False := by
  obtain ⟨m, hm, hr⟩ : ∃ m : Fin 5 → ℝ, (∃ i, m i ≠ 0) ∧ (∀ f : V →ᵃ[ℝ] ℝ,
      ∑ i, m i * f ((![p 1 2, p 0 3, p 0 1, p 0 2, p 1 4] : Fin 5 → V) i) = 0) ∧ m 4 ≤ 0 := by
    obtain ⟨m, hm, hr⟩ := five_dep ![p 1 2, p 0 3, p 0 1, p 0 2, p 1 4]
    rcases le_total (m 4) 0 with h | h
    · exact ⟨m, hm, hr, h⟩
    · refine ⟨-m, ?_, fun f => ?_, by simpa using h⟩
      · obtain ⟨i, hi⟩ := hm; exact ⟨i, by simpa using hi⟩
      · have := hr f
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, this, neg_zero]
  obtain ⟨hr, h5⟩ := hr
  have hr' : ∀ f : V →ᵃ[ℝ] ℝ, m 0 * f (p 1 2) + m 1 * f (p 0 3) + m 2 * f (p 0 1) + m 3 * f (p 0 2) =
      -m 4 * f (p 1 4) := by
    intro f
    have := hr f
    rw [Fin.sum_univ_five] at this
    simp at this
    linarith
  have c40 := S.pos 4 0 (by decide)
  have c41 := S.pos 4 1 (by decide)
  have c42 := S.pos 4 2 (by decide)
  have c43 := S.pos 4 3 (by decide)
  have hone : ∀ x, c 4 0 * F 4 0 x + c 4 1 * F 4 1 x + c 4 2 * F 4 2 x + c 4 3 * F 4 3 x = 1 := by
    intro x
    have := S.one 4 x
    rw [Fin.sum_univ_five, S.self] at this; linarith
  have hnn := coeff_nonneg
    (fun Z Y => (![c 4 0, c 4 1, c 4 2, c 4 3] : Fin 4 → ℝ) Z *
      ((![F 4 0, F 4 1, F 4 2, F 4 3] : Fin 4 → V →ᵃ[ℝ] ℝ) Z)
        ((![p 1 2, p 0 3, p 0 1, p 0 2] : Fin 4 → V) Y))
    (fun Z => (![c 4 0, c 4 1, c 4 2, c 4 3] : Fin 4 → ℝ) Z *
      ((![F 4 0, F 4 1, F 4 2, F 4 3] : Fin 4 → V →ᵃ[ℝ] ℝ) Z) (p 1 4))
    ![m 0, m 1, m 2, m 3] (-m 4) (by
      intro Z Y hZY
      fin_cases Z <;> fin_cases Y <;> try exact absurd rfl hZY
      · exact mul_neg_of_pos_of_neg c40 (S.outer' (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c40 (S.outer' (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c40 (S.outer' (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c41 (S.outer' (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c41 (S.outer (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c41 (S.neg_of_pos h3.2.2)
      · exact mul_neg_of_pos_of_neg c42 (S.outer (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c42 (S.neg_of_pos h1.2.2)
      · exact mul_neg_of_pos_of_neg c42 (S.outer (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c43 (S.neg_of_pos h4.2.2)
      · exact mul_neg_of_pos_of_neg c43 (S.outer (by decide) (by decide) (by decide))
      · exact mul_neg_of_pos_of_neg c43 (S.neg_of_pos h2.2.2)) (by
      intro Y
      rw [Fin.sum_univ_four]
      exact hone _) (by
      intro Z
      fin_cases Z
      · exact (mul_pos c40 (S.inner' (by decide) (by decide) (by decide))).le
      · refine (mul_eq_zero_of_right _ ?_).symm.le
        change F 4 1 (p 1 4) = 0
        rw [S.symm]; exact S.zero 4 1 (by decide)
      · exact (mul_pos c42 (S.inner' (by decide) (by decide) (by decide))).le
      · exact (mul_pos c43 (S.inner' (by decide) (by decide) (by decide))).le) (by
      intro Z
      have h6 := hr' ((![F 4 0, F 4 1, F 4 2, F 4 3] : Fin 4 → V →ᵃ[ℝ] ℝ) Z)
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination ((![c 4 0, c 4 1, c 4 2, c 4 3] : Fin 4 → ℝ) Z) * h6) (by linarith)
  have m0 : 0 ≤ m 0 := hnn 0
  have m1 : 0 ≤ m 1 := hnn 1
  have m2 : 0 ≤ m 2 := hnn 2
  have m3 : 0 ≤ m 3 := hnn 3
  -- the function of the body 3
  have hD : ∀ x, c 3 1 * F 3 1 x + c 3 4 * F 3 4 x = 1 + c 3 0 * F 0 3 x + c 3 2 * F 2 3 x := by
    intro x
    have := S.one 3 x
    rw [Fin.sum_univ_five, S.self, S.anti 0 3, S.anti 2 3] at this; linarith
  have d0 := S.pos 3 0 (by decide)
  have d1 := S.pos 3 1 (by decide)
  have d2 := S.pos 3 2 (by decide)
  have d4 := S.pos 3 4 (by decide)
  have g0 : 0 < c 3 1 * F 3 1 (p 1 2) + c 3 4 * F 3 4 (p 1 2) := by
    rw [hD]
    linarith [mul_pos d0 h4.2.1, mul_pos d2 (S.inner' (X := 2) (Y := 1) (Z := 3) (by decide) (by decide)
      (by decide))]
  have g1 : 0 < c 3 1 * F 3 1 (p 0 3) + c 3 4 * F 3 4 (p 0 3) := by
    linarith [mul_pos d1 (S.inner' (X := 3) (Y := 0) (Z := 1) (by decide) (by decide) (by decide)),
      mul_pos d4 (S.inner' (X := 3) (Y := 0) (Z := 4) (by decide) (by decide) (by decide))]
  have g2 : 0 < c 3 1 * F 3 1 (p 0 1) + c 3 4 * F 3 4 (p 0 1) := by
    rw [hD]
    linarith [mul_pos d0 (S.inner 0 1 3 (by decide) (by decide) (by decide)), mul_pos d2 h2.2.1]
  have g3 : 0 < c 3 1 * F 3 1 (p 0 2) + c 3 4 * F 3 4 (p 0 2) := by
    rw [hD]
    linarith [mul_pos d0 (S.inner 0 2 3 (by decide) (by decide) (by decide)),
      mul_pos d2 (S.inner' (X := 2) (Y := 0) (Z := 3) (by decide) (by decide) (by decide))]
  have g4 : c 3 1 * F 3 1 (p 1 4) + c 3 4 * F 3 4 (p 1 4) < 0 := by
    linarith [mul_neg_of_pos_of_neg d1 (S.outer' (X := 3) (u := 4) (Z := 1) (by decide) (by decide)
      (by decide)), mul_neg_of_pos_of_neg d4 (S.outer (X := 3) (u := 1) (Z := 4) (by decide)
      (by decide) (by decide))]
  have e : m 0 * (c 3 1 * F 3 1 (p 1 2) + c 3 4 * F 3 4 (p 1 2)) +
      m 1 * (c 3 1 * F 3 1 (p 0 3) + c 3 4 * F 3 4 (p 0 3)) +
      m 2 * (c 3 1 * F 3 1 (p 0 1) + c 3 4 * F 3 4 (p 0 1)) +
      m 3 * (c 3 1 * F 3 1 (p 0 2) + c 3 4 * F 3 4 (p 0 2)) +
      (-m 4) * -(c 3 1 * F 3 1 (p 1 4) + c 3 4 * F 3 4 (p 1 4)) = 0 := by
    linear_combination c 3 1 * hr' (F 3 1) + c 3 4 * hr' (F 3 4)
  have k0 := mul_nonneg m0 g0.le
  have k1 := mul_nonneg m1 g1.le
  have k2 := mul_nonneg m2 g2.le
  have k3 := mul_nonneg m3 g3.le
  have k4 := mul_nonneg (neg_nonneg.2 h5) (neg_pos.2 g4).le
  have z0 : m 0 = 0 := (mul_eq_zero.1 (by linarith)).resolve_right g0.ne'
  have z1 : m 1 = 0 := (mul_eq_zero.1 (by linarith)).resolve_right g1.ne'
  have z2 : m 2 = 0 := (mul_eq_zero.1 (by linarith)).resolve_right g2.ne'
  have z3 : m 3 = 0 := (mul_eq_zero.1 (by linarith)).resolve_right g3.ne'
  have z4 : m 4 = 0 := neg_eq_zero.1 ((mul_eq_zero.1 (by linarith)).resolve_right (neg_pos.2 g4).ne')
  obtain ⟨i, hi⟩ := hm
  fin_cases i
  · exact hi z0
  · exact hi z1
  · exact hi z2
  · exact hi z3
  · exact hi z4

/-- The remaining pattern, a five-cycle, is impossible too. -/
theorem Setting.step_three (S : Setting F c p) (h01 : Tri F p 0 1 4 3 2) (h02 : Tri F p 0 2 4 3 1)
    (h03 : Tri F p 0 3 2 1 4) (h04 : Tri F p 0 4 2 1 3) (h13 : Tri F p 1 3 0 4 2)
    (h23 : Tri F p 2 3 1 0 4) : False := by
  have c10 := S.pos 1 0 (by decide)
  have c12 := S.pos 1 2 (by decide)
  have c13 := S.pos 1 3 (by decide)
  have c14 := S.pos 1 4 (by decide)
  have c40 := S.pos 4 0 (by decide)
  have c41 := S.pos 4 1 (by decide)
  have c42 := S.pos 4 2 (by decide)
  have c43 := S.pos 4 3 (by decide)
  -- three anticones of the body 1, of the labels 3, 0, 4
  have hB : ∀ {x v0 v1 v2 : V}, (0 ≤ F 1 3 x ∧ 0 ≤ F 1 0 x ∧ 0 ≤ F 1 4 x ∧ 0 ≤ F 1 2 x) →
      (F 1 0 v0 < 0 ∧ F 1 4 v0 < 0 ∧ F 1 2 v0 < 0) → (F 1 3 v1 < 0 ∧ F 1 4 v1 < 0 ∧ F 1 2 v1 < 0) →
      (F 1 3 v2 < 0 ∧ F 1 0 v2 < 0 ∧ F 1 2 v2 < 0) → ∀ {t m0 m1 m2 : ℝ},
      (∀ g : V →ᵃ[ℝ] ℝ, m0 * g v0 + m1 * g v1 + m2 * g v2 = t * g x) →
      t = 0 ∧ m0 = 0 ∧ m1 = 0 ∧ m2 = 0 := by
    intro x v0 v1 v2 hx h0 h1 h2 t m0 m1 m2 hr
    refine three_anticones (f := ![c 1 3 • F 1 3, c 1 0 • F 1 0, c 1 4 • F 1 4, c 1 2 • F 1 2])
      (fun x => ?_) (fun i => ?_) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hr
    · have := S.one 1 x
      rw [Fin.sum_univ_five, S.self] at this
      simp; linarith
    · fin_cases i
      · exact mul_nonneg c13.le hx.1
      · exact mul_nonneg c10.le hx.2.1
      · exact mul_nonneg c14.le hx.2.2.1
      · exact mul_nonneg c12.le hx.2.2.2
    · exact mul_neg_of_pos_of_neg c10 h0.1
    · exact mul_neg_of_pos_of_neg c14 h0.2.1
    · exact mul_neg_of_pos_of_neg c12 h0.2.2
    · exact mul_neg_of_pos_of_neg c13 h1.1
    · exact mul_neg_of_pos_of_neg c14 h1.2.1
    · exact mul_neg_of_pos_of_neg c12 h1.2.2
    · exact mul_neg_of_pos_of_neg c13 h2.1
    · exact mul_neg_of_pos_of_neg c10 h2.2.1
    · exact mul_neg_of_pos_of_neg c12 h2.2.2
  -- three anticones of the body 4, of the labels 3, 2, 1
  have hE : ∀ {x v0 v1 v2 : V}, (0 ≤ F 4 3 x ∧ 0 ≤ F 4 2 x ∧ 0 ≤ F 4 1 x ∧ 0 ≤ F 4 0 x) →
      (F 4 2 v0 < 0 ∧ F 4 1 v0 < 0 ∧ F 4 0 v0 < 0) → (F 4 3 v1 < 0 ∧ F 4 1 v1 < 0 ∧ F 4 0 v1 < 0) →
      (F 4 3 v2 < 0 ∧ F 4 2 v2 < 0 ∧ F 4 0 v2 < 0) → ∀ {t m0 m1 m2 : ℝ},
      (∀ g : V →ᵃ[ℝ] ℝ, m0 * g v0 + m1 * g v1 + m2 * g v2 = t * g x) →
      t = 0 ∧ m0 = 0 ∧ m1 = 0 ∧ m2 = 0 := by
    intro x v0 v1 v2 hx h0 h1 h2 t m0 m1 m2 hr
    refine three_anticones (f := ![c 4 3 • F 4 3, c 4 2 • F 4 2, c 4 1 • F 4 1, c 4 0 • F 4 0])
      (fun x => ?_) (fun i => ?_) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hr
    · have := S.one 4 x
      rw [Fin.sum_univ_five, S.self] at this
      simp; linarith
    · fin_cases i
      · exact mul_nonneg c43.le hx.1
      · exact mul_nonneg c42.le hx.2.1
      · exact mul_nonneg c41.le hx.2.2.1
      · exact mul_nonneg c40.le hx.2.2.2
    · exact mul_neg_of_pos_of_neg c42 h0.1
    · exact mul_neg_of_pos_of_neg c41 h0.2.1
    · exact mul_neg_of_pos_of_neg c40 h0.2.2
    · exact mul_neg_of_pos_of_neg c43 h1.1
    · exact mul_neg_of_pos_of_neg c41 h1.2.1
    · exact mul_neg_of_pos_of_neg c40 h1.2.2
    · exact mul_neg_of_pos_of_neg c43 h2.1
    · exact mul_neg_of_pos_of_neg c42 h2.2.1
    · exact mul_neg_of_pos_of_neg c40 h2.2.2
  -- the points of the bodies 1 and 4
  have b01 : 0 ≤ F 1 3 (p 0 1) ∧ 0 ≤ F 1 0 (p 0 1) ∧ 0 ≤ F 1 4 (p 0 1) ∧ 0 ≤ F 1 2 (p 0 1) :=
    ⟨(S.inner' (by decide) (by decide) (by decide)).le, by
      rw [S.symm]; exact (S.zero 1 0 (by decide)).symm.le,
      (S.inner' (by decide) (by decide) (by decide)).le, (S.inner' (by decide) (by decide) (by decide)).le⟩
  have b13 : 0 ≤ F 1 3 (p 1 3) ∧ 0 ≤ F 1 0 (p 1 3) ∧ 0 ≤ F 1 4 (p 1 3) ∧ 0 ≤ F 1 2 (p 1 3) :=
    ⟨(S.zero 1 3 (by decide)).symm.le, (S.inner _ _ _ (by decide) (by decide) (by decide)).le,
      (S.inner _ _ _ (by decide) (by decide) (by decide)).le,
      (S.inner _ _ _ (by decide) (by decide) (by decide)).le⟩
  have e04 : 0 ≤ F 4 3 (p 0 4) ∧ 0 ≤ F 4 2 (p 0 4) ∧ 0 ≤ F 4 1 (p 0 4) ∧ 0 ≤ F 4 0 (p 0 4) :=
    ⟨(S.inner' (by decide) (by decide) (by decide)).le, (S.inner' (by decide) (by decide) (by decide)).le,
      (S.inner' (by decide) (by decide) (by decide)).le, by
      rw [S.symm]; exact (S.zero 4 0 (by decide)).symm.le⟩
  -- the points in the anticones of the body 1
  have a04 : F 1 0 (p 0 4) < 0 ∧ F 1 4 (p 0 4) < 0 ∧ F 1 2 (p 0 4) < 0 :=
    ⟨S.outer' (by decide) (by decide) (by decide), S.outer (by decide) (by decide) (by decide),
      S.neg_of_pos h04.1⟩
  have a23 : F 1 3 (p 2 3) < 0 ∧ F 1 4 (p 2 3) < 0 ∧ F 1 2 (p 2 3) < 0 :=
    ⟨S.outer (by decide) (by decide) (by decide), S.neg_of_pos h23.2.2,
      S.outer' (by decide) (by decide) (by decide)⟩
  have a02 : F 1 3 (p 0 2) < 0 ∧ F 1 0 (p 0 2) < 0 ∧ F 1 2 (p 0 2) < 0 :=
    ⟨S.neg_of_pos h02.2.1, S.outer' (by decide) (by decide) (by decide),
      S.outer (by decide) (by decide) (by decide)⟩
  have a03 : F 1 3 (p 0 3) < 0 ∧ F 1 0 (p 0 3) < 0 ∧ F 1 2 (p 0 3) < 0 :=
    ⟨S.outer (by decide) (by decide) (by decide), S.outer' (by decide) (by decide) (by decide),
      S.neg_of_pos h03.1⟩
  -- the points in the anticones of the body 4
  have q01 : F 4 2 (p 0 1) < 0 ∧ F 4 1 (p 0 1) < 0 ∧ F 4 0 (p 0 1) < 0 :=
    ⟨S.neg_of_pos h01.2.2, S.outer (by decide) (by decide) (by decide),
      S.outer' (by decide) (by decide) (by decide)⟩
  have q02 : F 4 2 (p 0 2) < 0 ∧ F 4 1 (p 0 2) < 0 ∧ F 4 0 (p 0 2) < 0 :=
    ⟨S.outer (by decide) (by decide) (by decide), S.neg_of_pos h02.2.2,
      S.outer' (by decide) (by decide) (by decide)⟩
  have q03 : F 4 3 (p 0 3) < 0 ∧ F 4 1 (p 0 3) < 0 ∧ F 4 0 (p 0 3) < 0 :=
    ⟨S.outer (by decide) (by decide) (by decide), S.neg_of_pos h03.2.1,
      S.outer' (by decide) (by decide) (by decide)⟩
  have q13 : F 4 3 (p 1 3) < 0 ∧ F 4 1 (p 1 3) < 0 ∧ F 4 0 (p 1 3) < 0 :=
    ⟨S.outer (by decide) (by decide) (by decide), S.outer' (by decide) (by decide) (by decide),
      S.neg_of_pos h13.1⟩
  have q23 : F 4 3 (p 2 3) < 0 ∧ F 4 2 (p 2 3) < 0 ∧ F 4 0 (p 2 3) < 0 :=
    ⟨S.outer (by decide) (by decide) (by decide), S.outer' (by decide) (by decide) (by decide),
      S.neg_of_pos h23.2.1⟩
  -- the plane through three of the points
  obtain ⟨G, hG0, hG⟩ := exists_plane ![p 0 1, p 0 4, p 2 3]
  have G01 : G (p 0 1, 1) = 0 := hG 0
  have G04 : G (p 0 4, 1) = 0 := hG 1
  have G23 : G (p 2 3, 1) = 0 := hG 2
  have s1 : 0 < G (p 0 2, 1) * G (p 0 3, 1) := by
    by_contra hcon
    obtain ⟨t, t0, t1, ht⟩ := exists_zero_segment (not_lt.1 hcon)
    obtain ⟨m, ⟨i, hi⟩, hr⟩ := four_dep hG0 ![p 0 1, p 0 4, p 2 3, AffineMap.lineMap (p 0 2) (p 0 3) t]
      (by intro i; fin_cases i
          · exact G01
          · exact G04
          · exact G23
          · exact (segment_apply_lin G _ _ _).trans ht)
    obtain ⟨z0, z1, z2, z3⟩ := hB b01 a04 a23
      (v2 := AffineMap.lineMap (p 0 2) (p 0 3) t) (t := -m 0) (m0 := m 1) (m1 := m 2) (m2 := m 3)
      ⟨by rw [segment_apply]; exact mix_neg t0 t1 a02.1 a03.1,
        by rw [segment_apply]; exact mix_neg t0 t1 a02.2.1 a03.2.1,
        by rw [segment_apply]; exact mix_neg t0 t1 a02.2.2 a03.2.2⟩ (by
        intro g
        have := hr g
        rw [Fin.sum_univ_four] at this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
        linarith)
    fin_cases i
    · exact hi (neg_eq_zero.1 z0)
    · exact hi z1
    · exact hi z2
    · exact hi z3
  have s2 : 0 < G (p 0 3, 1) * G (p 1 3, 1) := by
    by_contra hcon
    obtain ⟨t, t0, t1, ht⟩ := exists_zero_segment (not_lt.1 hcon)
    obtain ⟨m, ⟨i, hi⟩, hr⟩ := four_dep hG0 ![p 0 1, p 0 4, p 2 3, AffineMap.lineMap (p 0 3) (p 1 3) t]
      (by intro i; fin_cases i
          · exact G01
          · exact G04
          · exact G23
          · exact (segment_apply_lin G _ _ _).trans ht)
    obtain ⟨z0, z1, z2, z3⟩ := hE e04 q01 (v1 := AffineMap.lineMap (p 0 3) (p 1 3) t) (v2 := p 2 3)
      (t := -m 1) (m0 := m 0) (m1 := m 3) (m2 := m 2)
      ⟨by rw [segment_apply]; exact mix_neg t0 t1 q03.1 q13.1,
        by rw [segment_apply]; exact mix_neg t0 t1 q03.2.1 q13.2.1,
        by rw [segment_apply]; exact mix_neg t0 t1 q03.2.2 q13.2.2⟩ q23 (by
        intro g
        have := hr g
        rw [Fin.sum_univ_four] at this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
        linarith)
    fin_cases i
    · exact hi z1
    · exact hi (neg_eq_zero.1 z0)
    · exact hi z3
    · exact hi z2
  have s3 : 0 < G (p 0 2, 1) * G (p 1 3, 1) := by
    have h1 : 0 < (G (p 0 2, 1) * G (p 1 3, 1)) * (G (p 0 3, 1) * G (p 0 3, 1)) := by
      have := mul_pos s1 s2
      linarith
    by_contra h2
    linarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h2)) (mul_self_nonneg (G (p 0 3, 1)))]
  -- a dependence of five of the points
  obtain ⟨m, ⟨i, hi⟩, hr⟩ := five_dep ![p 0 1, p 0 4, p 2 3, p 0 2, p 1 3]
  have hrG : m 3 * G (p 0 2, 1) + m 4 * G (p 1 3, 1) = 0 := by
    let g : V →ᵃ[ℝ] ℝ := (G.comp (LinearMap.inl ℝ V ℝ)).toAffineMap + AffineMap.const ℝ V (G (0, 1))
    have hg : ∀ x : V, g x = G (x, 1) := by
      intro x
      have : ((x, 1) : V × ℝ) = (x, 0) + (0, 1) := by simp
      rw [this, map_add]; simp [g]
    have := hr g
    rw [Fin.sum_univ_five] at this
    simp only [hg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    rw [G01, G04, G23] at this
    linarith
  have hr' : ∀ g : V →ᵃ[ℝ] ℝ, m 0 * g (p 0 1) + m 1 * g (p 0 4) + m 2 * g (p 2 3) + m 3 * g (p 0 2) +
      m 4 * g (p 1 3) = 0 := by
    intro g
    have := hr g
    rw [Fin.sum_univ_five] at this
    simpa using this
  -- with positive coefficient at `p 0 2` and negative at `p 1 3` there is a contradiction
  have key : ∀ x y z s q : ℝ, 0 < s → 0 < q → (∀ g : V →ᵃ[ℝ] ℝ, x * g (p 0 1) + y * g (p 0 4) +
      z * g (p 2 3) + s * g (p 0 2) = q * g (p 1 3)) → False := by
    intro x y z s q hs hq h
    rcases le_or_gt 0 x with hx | hx
    · have hd : 0 < x + s := by linarith
      have u0 : 0 ≤ s / (x + s) := (div_pos hs hd).le
      have u1 : s / (x + s) ≤ 1 := (div_le_one hd).2 (by linarith)
      obtain ⟨-, -, z1, -⟩ := hE e04 (v0 := AffineMap.lineMap (p 0 1) (p 0 2) (s / (x + s)))
        (v1 := p 1 3) (v2 := p 2 3) (t := y) (m0 := -(x + s)) (m1 := q) (m2 := -z)
        ⟨by rw [segment_apply]; exact mix_neg u0 u1 q01.1 q02.1,
          by rw [segment_apply]; exact mix_neg u0 u1 q01.2.1 q02.2.1,
          by rw [segment_apply]; exact mix_neg u0 u1 q01.2.2 q02.2.2⟩ q13 q23 (by
          intro g
          have h1 := h g
          have h2 : (x + s) * ((1 - s / (x + s)) * g (p 0 1) + s / (x + s) * g (p 0 2)) =
              x * g (p 0 1) + s * g (p 0 2) := by field_simp; ring
          rw [segment_apply]
          linarith)
      linarith
    · have hd : 0 < q + -x := by linarith
      have u0 : 0 ≤ -x / (q + -x) := (div_pos (by linarith) hd).le
      have u1 : 0 ≤ 1 - -x / (q + -x) := sub_nonneg.2 ((div_le_one hd).2 (by linarith))
      obtain ⟨-, -, -, z1⟩ := hB (x := AffineMap.lineMap (p 1 3) (p 0 1) (-x / (q + -x)))
        ⟨by rw [segment_apply]; exact add_nonneg (mul_nonneg u1 b13.1) (mul_nonneg u0 b01.1),
          by rw [segment_apply]; exact add_nonneg (mul_nonneg u1 b13.2.1) (mul_nonneg u0 b01.2.1),
          by rw [segment_apply]; exact add_nonneg (mul_nonneg u1 b13.2.2.1) (mul_nonneg u0 b01.2.2.1),
          by rw [segment_apply]; exact add_nonneg (mul_nonneg u1 b13.2.2.2) (mul_nonneg u0 b01.2.2.2)⟩
        a04 a23 a02 (t := q + -x) (m0 := y) (m1 := z) (m2 := s) (by
          intro g
          have h1 := h g
          have h2 : (q + -x) * ((1 - -x / (q + -x)) * g (p 1 3) + -x / (q + -x) * g (p 0 1)) =
              q * g (p 1 3) + -x * g (p 0 1) := by field_simp; ring
          rw [segment_apply]
          linarith)
      linarith
  rcases lt_trichotomy (m 3) 0 with h3 | h3 | h3
  · -- change all signs
    have h4 : 0 < m 4 := by
      by_contra h4
      have k1 : m 3 * (G (p 0 2, 1) * G (p 1 3, 1)) + m 4 * (G (p 1 3, 1) * G (p 1 3, 1)) = 0 := by
        linear_combination G (p 1 3, 1) * hrG
      linarith [mul_neg_of_neg_of_pos h3 s3,
        mul_nonneg (neg_nonneg.2 (not_lt.1 h4)) (mul_self_nonneg (G (p 1 3, 1)))]
    exact key (-m 0) (-m 1) (-m 2) (-m 3) (m 4) (by linarith) h4 fun g => by linarith [hr' g]
  · have h4 : m 4 = 0 := by
      rw [h3, zero_mul, zero_add] at hrG
      rcases mul_eq_zero.1 hrG with h | h
      · exact h
      · rw [h, mul_zero] at s3; exact absurd s3 (lt_irrefl 0)
    obtain ⟨z0, z1, z2, -⟩ := hB b01 a04 a23 a02 (t := -m 0) (m0 := m 1) (m1 := m 2) (m2 := 0) (by
      intro g
      have := hr' g
      rw [h3, h4] at this; linarith)
    fin_cases i
    · exact hi (neg_eq_zero.1 z0)
    · exact hi z1
    · exact hi z2
    · exact hi h3
    · exact hi h4
  · have h4 : m 4 < 0 := by
      by_contra h4
      have k1 : m 3 * (G (p 0 2, 1) * G (p 1 3, 1)) + m 4 * (G (p 1 3, 1) * G (p 1 3, 1)) = 0 := by
        linear_combination G (p 1 3, 1) * hrG
      linarith [mul_pos h3 s3, mul_nonneg (not_lt.1 h4) (mul_self_nonneg (G (p 1 3, 1)))]
    exact key (m 0) (m 1) (m 2) (m 3) (-m 4) h3 (by linarith) fun g => by linarith [hr' g]

end Steps
