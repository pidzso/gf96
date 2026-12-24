/-! ### Every sign pattern is one of the two -/

/-- The number (0 to 9) of a set of three labels, given by its bit mask. -/
def setNo (s : ℕ) : ℕ :=
  match s with
  | 7 => 0 | 11 => 1 | 19 => 2 | 13 => 3 | 21 => 4 | 25 => 5 | 14 => 6 | 22 => 7 | 26 => 8 | _ => 9

/-- The number (0 to 9) of the set of three labels `x, y, z`. -/
def tripleNo (x y z : Fin 5) : ℕ := setNo (2 ^ x.val + 2 ^ y.val + 2 ^ z.val)

/-- `x, y, z` is an even permutation of the increasing order. -/
def evenOrder (x y z : Fin 5) : Bool := (x < y) ^^ (y < z) ^^ (x < z)

/-- The sign pattern with number `m`: bit `k` says that the triple with number `k` is in increasing
cyclic order at the point of the other two labels. -/
def pat (m : ℕ) (x y z : Fin 5) : Bool := evenOrder x y z == m.testBit (tripleNo x y z)

def patOne (m : ℕ) (a b c d e : Fin 5) : Bool :=
  pat m e b c && pat m e c d && pat m e d b && pat m e a d

def patThree (m : ℕ) (a b c d e : Fin 5) : Bool :=
  pat m e d c && pat m e d b && pat m c b e && pat m c b d && pat m a e c && pat m b a e

def distinct5 (a b c d e : Fin 5) : Bool :=
  a != b && a != c && a != d && a != e && b != c && b != d && b != e && c != d && c != e && d != e

def fives : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap fun a => (List.finRange 5).flatMap fun b =>
    (List.finRange 5).flatMap fun c => (List.finRange 5).flatMap fun d =>
      ((List.finRange 5).filter fun e => distinct5 a b c d e).map fun e => (a, b, c, d, e)

/-- Each of the 1024 patterns contains one of the two, for some naming of the labels. -/
theorem patterns : (List.range 1024).all (fun m => fives.any fun s =>
    patOne m s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ||
      patThree m s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) = true := by decide +kernel

theorem injective_of_distinct5 {a b c d e : Fin 5} (h : distinct5 a b c d e = true) :
    Function.Injective ![a, b, c, d, e] := by
  simp only [distinct5, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hij; first | exact absurd hij ‹_› | exact absurd hij.symm ‹_›)

theorem mem_fives {s : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5} (h : s ∈ fives) :
    distinct5 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = true := by
  simp only [fives, List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨a, -, b, -, c, -, d, -, e, ⟨-, h⟩, rfl⟩ := h
  exact h

/-- The ten ways to write five labels as an increasing pair and an increasing triple. -/
def isIncreasing (u v x y z : Fin 5) : Bool :=
    (u == 3 && v == 4 && x == 0 && y == 1 && z == 2) ||
    (u == 2 && v == 4 && x == 0 && y == 1 && z == 3) ||
    (u == 2 && v == 3 && x == 0 && y == 1 && z == 4) ||
    (u == 1 && v == 4 && x == 0 && y == 2 && z == 3) ||
    (u == 1 && v == 3 && x == 0 && y == 2 && z == 4) ||
    (u == 1 && v == 2 && x == 0 && y == 3 && z == 4) ||
    (u == 0 && v == 4 && x == 1 && y == 2 && z == 3) ||
    (u == 0 && v == 3 && x == 1 && y == 2 && z == 4) ||
    (u == 0 && v == 2 && x == 1 && y == 3 && z == 4) ||
    (u == 0 && v == 1 && x == 2 && y == 3 && z == 4)

theorem increasing_cases : ∀ u v x y z : Fin 5, (!distinct5 u v x y z || !decide (u < v) ||
    !decide (x < y) || !decide (y < z) || isIncreasing u v x y z) = true := by
  decide +kernel

/-- The sign patterns of the setting are among the 1024. -/
theorem Setting.exists_pattern {F : Fin 5 → Fin 5 → V →ᵃ[ℝ] ℝ} {c : Fin 5 → Fin 5 → ℝ}
    {p : Fin 5 → Fin 5 → V} (S : Setting F c p) : ∃ m < 1024, ∀ u v x y z : Fin 5,
      Function.Injective ![u, v, x, y, z] → pat m x y z = true → Tri F p u v x y z := by
  classical
  let T : Fin 10 → Prop := ![Tri F p 3 4 0 1 2, Tri F p 2 4 0 1 3, Tri F p 2 3 0 1 4,
    Tri F p 1 4 0 2 3, Tri F p 1 3 0 2 4, Tri F p 1 2 0 3 4, Tri F p 0 4 1 2 3, Tri F p 0 3 1 2 4,
    Tri F p 0 2 1 3 4, Tri F p 0 1 2 3 4]
  let m := Nat.ofBits fun i => decide (T i)
  have hbit : ∀ i : Fin 10, m.testBit i = true ↔ T i := fun i => by
    rw [Nat.testBit_ofBits_lt _ _ i.2]; simp
  refine ⟨m, Nat.ofBits_lt_two_pow _, ?_⟩
  -- rotation and exchange of the two labels of the point
  have rot : ∀ {u v x y z}, Tri F p u v x y z → Tri F p u v y z x := fun h => ⟨h.2.1, h.2.2, h.1⟩
  have swp : ∀ {u v x y z}, Tri F p u v x y z → Tri F p v u x y z := fun {u v _ _ _} h => by
    unfold Tri at h ⊢; rwa [S.symm v u]
  -- increasing triples
  have inc : ∀ u v x y z : Fin 5, u < v → x < y → y < z → Function.Injective ![u, v, x, y, z] →
      (m.testBit (tripleNo x y z) = true ↔ Tri F p u v x y z) := by
    intro u v x y z h1 h2 h3 h4
    have n1 : u ≠ x := h4.ne (a₁ := 0) (a₂ := 2) (by decide)
    have n2 : u ≠ y := h4.ne (a₁ := 0) (a₂ := 3) (by decide)
    have n3 : u ≠ z := h4.ne (a₁ := 0) (a₂ := 4) (by decide)
    have n4 : v ≠ x := h4.ne (a₁ := 1) (a₂ := 2) (by decide)
    have n5 : v ≠ y := h4.ne (a₁ := 1) (a₂ := 3) (by decide)
    have n6 : v ≠ z := h4.ne (a₁ := 1) (a₂ := 4) (by decide)
    have h5 : distinct5 u v x y z = true := by
      simp [distinct5, n1, n2, n3, n4, n5, n6, h1.ne, h2.ne, h3.ne, (h2.trans h3).ne]
    have := increasing_cases u v x y z
    simp only [h5, h1, h2, h3, decide_true, Bool.not_true, Bool.false_or, isIncreasing, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq] at this
    rcases this with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    · exact hbit 0
    · exact hbit 1
    · exact hbit 2
    · exact hbit 3
    · exact hbit 4
    · exact hbit 5
    · exact hbit 6
    · exact hbit 7
    · exact hbit 8
    · exact hbit 9
  -- all orders of the triple, with `u < v`
  have ord : ∀ u v x y z : Fin 5, u < v → Function.Injective ![u, v, x, y, z] →
      pat m x y z = true → Tri F p u v x y z := by
    intro u v x y z h1 h2 h3
    have hs := S.signs h2
    have d1 : x ≠ y := h2.ne (a₁ := 2) (a₂ := 3) (by decide)
    have d2 : x ≠ z := h2.ne (a₁ := 2) (a₂ := 4) (by decide)
    have d3 : y ≠ z := h2.ne (a₁ := 3) (a₂ := 4) (by decide)
    have excl : ∀ {x y z}, Tri F p u v x y z → Tri F p u v x z y → False := fun {x y z} a b => by
      have := S.anti x y (p u v)
      linarith [a.1, b.2.2]
    have jxzy : Function.Injective ![u, v, x, z, y] := by
      have := h2.comp (show Function.Injective ![0, 1, 2, 4, 3] by decide)
      convert this using 1
      ext t; fin_cases t <;> rfl
    have jzxy : Function.Injective ![u, v, z, x, y] := by
      have := h2.comp (show Function.Injective ![0, 1, 4, 2, 3] by decide)
      convert this using 1
      ext t; fin_cases t <;> rfl
    have jyxz : Function.Injective ![u, v, y, x, z] := by
      have := h2.comp (show Function.Injective ![0, 1, 3, 2, 4] by decide)
      convert this using 1
      ext t; fin_cases t <;> rfl
    have jyzx : Function.Injective ![u, v, y, z, x] := by
      have := h2.comp (show Function.Injective ![0, 1, 3, 4, 2] by decide)
      convert this using 1
      ext t; fin_cases t <;> rfl
    have jzyx : Function.Injective ![u, v, z, y, x] := by
      have := h2.comp (show Function.Injective ![0, 1, 4, 3, 2] by decide)
      convert this using 1
      ext t; fin_cases t <;> rfl
    simp only [pat, beq_iff_eq] at h3
    rcases lt_or_gt_of_ne d1 with a | a <;> rcases lt_or_gt_of_ne d3 with b | b <;>
      rcases lt_or_gt_of_ne d2 with e | e
    · -- x < y < z
      rw [show evenOrder x y z = true by simp [evenOrder, a, b, e]] at h3
      exact (inc u v x y z h1 a b h2).1 h3.symm
    · exact absurd (a.trans b) (not_lt.2 e.le)
    · -- x < z < y
      rw [show evenOrder x y z = false by simp [evenOrder, a, not_lt.2 b.le, e]] at h3
      have hn := (inc u v x z y h1 e b jxzy).not.1 (by
        rw [show tripleNo x z y = tripleNo x y z by unfold tripleNo; congr 1; ring, ← h3]; simp)
      exact hs.resolve_right hn
    · -- z < x < y
      rw [show evenOrder x y z = true by simp [evenOrder, a, not_lt.2 b.le, not_lt.2 e.le]] at h3
      refine rot ((inc u v z x y h1 e a jzxy).1 ?_)
      rw [show tripleNo z x y = tripleNo x y z by unfold tripleNo; congr 1; ring, ← h3]
    · -- y < x < z
      rw [show evenOrder x y z = false by simp [evenOrder, not_lt.2 a.le, b, e]] at h3
      have hn := (inc u v y x z h1 a e jyxz).not.1 (by
        rw [show tripleNo y x z = tripleNo x y z by unfold tripleNo; congr 1; ring, ← h3]; simp)
      exact hs.resolve_right fun h => hn (rot (rot h))
    · -- y < z < x
      rw [show evenOrder x y z = true by simp [evenOrder, not_lt.2 a.le, b, not_lt.2 e.le]] at h3
      refine rot (rot ((inc u v y z x h1 b e jyzx).1 ?_))
      rw [show tripleNo y z x = tripleNo x y z by unfold tripleNo; congr 1; ring, ← h3]
    · exact absurd (b.trans a) (not_lt.2 e.le)
    · -- z < y < x
      rw [show evenOrder x y z = false by simp [evenOrder, not_lt.2 a.le, not_lt.2 b.le, not_lt.2 e.le]] at h3
      have hn := (inc u v z y x h1 b a jzyx).not.1 (by
        rw [show tripleNo z y x = tripleNo x y z by unfold tripleNo; congr 1; ring, ← h3]; simp)
      exact hs.resolve_right fun h => hn (rot h)
  intro u v x y z h1 h2
  rcases lt_or_gt_of_ne (h1.ne (a₁ := 0) (a₂ := 1) (by decide)) with h | h
  · exact ord u v x y z h h1 h2
  · refine swp (ord v u x y z h ?_ h2)
    have := h1.comp (Equiv.swap (0 : Fin 5) 1).injective
    convert this using 1
    ext i; fin_cases i <;> rfl

/-- **The affine setting with five labels is impossible.** -/
theorem no_five_setting {F : Fin 5 → Fin 5 → V →ᵃ[ℝ] ℝ} {c : Fin 5 → Fin 5 → ℝ}
    {p : Fin 5 → Fin 5 → V} : ¬ Setting F c p := by
  intro S
  obtain ⟨m, hm, hT⟩ := S.exists_pattern
  have h := List.all_eq_true.1 patterns m (List.mem_range.2 hm)
  obtain ⟨⟨a, b, c', d, e⟩, hs, h⟩ := List.any_eq_true.1 h
  have hd := mem_fives hs
  have hinj := injective_of_distinct5 hd
  have S' := S.relabel (permOf _ hinj)
  -- a pattern bit gives the signs, for the new names
  have tr : ∀ i j k l n : Fin 5, Function.Injective ![i, j, k, l, n] →
      pat m (![a, b, c', d, e] k) (![a, b, c', d, e] l) (![a, b, c', d, e] n) = true →
      Tri (fun X Y => F (permOf _ hinj X) (permOf _ hinj Y))
        (fun X Y => p (permOf _ hinj X) (permOf _ hinj Y)) i j k l n := by
    intro i j k l n h1 h2
    refine hT (![a, b, c', d, e] i) (![a, b, c', d, e] j) _ _ _ ?_ h2
    have := hinj.comp h1
    convert this using 1
    ext t; fin_cases t <;> rfl
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [patOne, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact S'.step_one (tr 0 3 4 1 2 (by decide) h1) (tr 0 1 4 2 3 (by decide) h2)
      (tr 0 2 4 3 1 (by decide) h3) (tr 1 2 4 0 3 (by decide) h4)
  · simp only [patThree, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact S'.step_three (tr 0 1 4 3 2 (by decide) h1) (tr 0 2 4 3 1 (by decide) h2)
      (tr 0 3 2 1 4 (by decide) h3) (tr 0 4 2 1 3 (by decide) h4) (tr 1 3 0 4 2 (by decide) h5)
      (tr 2 3 1 0 4 (by decide) h6)
