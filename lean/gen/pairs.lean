/-! ## Pairs that touch, pairs that are apart, and translations of a group -/

/-- Multipliers which show that two polytopes have no common point: integers `l ≥ 0` on half-spaces of
the two lists with `∑ l (a, b, c) = 0` and `∑ l h < 0`. -/
def apartCheck (A B : List HS) (M : List (ℤ × HS)) : Bool :=
  M.all (fun t => decide (0 ≤ t.1) && (A.any (fun s => s.eqb t.2) || B.any (fun s => s.eqb t.2))) &&
  decide ((M.map fun t => t.1 * t.2.a).sum = 0) && decide ((M.map fun t => t.1 * t.2.b).sum = 0) &&
  decide ((M.map fun t => t.1 * t.2.c).sum = 0) && decide ((M.map fun t => t.1 * t.2.h).sum < 0)

theorem apart_of_check {A B : List HS} {M : List (ℤ × HS)} (h : apartCheck A B M = true) :
    poly A ∩ poly B = ∅ := by
  simp only [apartCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq, HS.eqb_iff] at h
  obtain ⟨⟨⟨⟨hM, ha⟩, hb⟩, hc⟩, hh⟩ := h
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hxA, hxB⟩ := hx
  have key : ∀ L : List (ℤ × HS),
      (∀ t ∈ L, 0 ≤ t.1 ∧ ((∃ s ∈ A, s = t.2) ∨ ∃ s ∈ B, s = t.2)) →
      (((L.map fun t => t.1 * t.2.a).sum : ℤ) : ℝ) * x 0 + (((L.map fun t => t.1 * t.2.b).sum : ℤ) : ℝ) * x 1 +
        (((L.map fun t => t.1 * t.2.c).sum : ℤ) : ℝ) * x 2 ≤ (((L.map fun t => t.1 * t.2.h).sum : ℤ) : ℝ) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons t L ih =>
      intro hL
      have h1 := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
      obtain ⟨h0, hmem⟩ := hL t (List.mem_cons_self ..)
      have h2 : t.2.vec ⬝ᵥ x ≤ (t.2.h : ℝ) := by
        rcases hmem with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
        · rw [← he]; exact hxA s hs
        · rw [← he]; exact hxB s hs
      rw [dot3] at h2
      simp only [HS.vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
      have h3 : (0 : ℝ) ≤ t.1 := by exact_mod_cast h0
      simp only [List.map_cons, List.sum_cons]
      push_cast at h1 ⊢
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have h1 := key M hM
  have h2 : (((M.map fun t => t.1 * t.2.h).sum : ℤ) : ℝ) < 0 := by exact_mod_cast hh
  rw [ha, hb, hc] at h1
  simp only [Int.cast_zero, zero_mul, add_zero] at h1
  linarith

/-- A row whose mark is checked for the split of its first body alone gives a disc in both bodies. -/
theorem touch_of_check {P : List (List HS)} {n : ℕ} {r : Row} (h : r.check P (n + 1) (2 ^ r.i) = true) :
    ∃ N p : V, ∃ ρ > 0, N ≠ 0 ∧ disc N p ρ ⊆
      bodies P (n + 1) (Fin.ofNat (n + 1) r.i) ∩ bodies P (n + 1) (Fin.ofNat (n + 1) r.j) := by
  obtain ⟨-, hv⟩ := Row.valid_of_check h
  obtain ⟨ρ, hρ, hd⟩ := hv.disc_subset
  exact ⟨_, _, ρ, hρ, hv.normal_ne, hd⟩

/-- The pair `i < j` is in the list `T` of the pairs that touch, or the list `A` holds multipliers
which show that the two bodies have no common point. -/
def pairOK (P : List (List HS)) (T : List Row) (A : List (ℕ × ℕ × List (ℤ × HS))) (i j : ℕ) : Bool :=
  decide (¬ i < j) || T.any (fun r => decide (r.i = i) && decide (r.j = j)) ||
    A.any (fun t => decide (t.1 = i) && decide (t.2.1 = j) && apartCheck (P.getD i []) (P.getD j []) t.2.2)

theorem apart_of_pairOK {P : List (List HS)} {T : List Row} {A : List (ℕ × ℕ × List (ℤ × HS))} {n : ℕ}
    {i j : Fin n} (h : pairOK P T A i j = true) (hij : i < j)
    (hT : ∀ r ∈ T, ¬ (r.i = i.val ∧ r.j = j.val)) : bodies P n i ∩ bodies P n j = ∅ := by
  simp only [pairOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (h1 | ⟨r, hr, h2, h3⟩) | ⟨t, -, -, h4⟩
  · exact absurd (Fin.lt_def.1 hij) h1
  · exact absurd ⟨h2, h3⟩ (hT r hr)
  · exact apart_of_check h4

/-- A translate of a set on one side of a plane, in a direction that does not cross the plane, stays on
that side. -/
theorem translate_disjoint {A B : Set V} {N v : V} {h t : ℝ} (hN : N ≠ 0) (hA : ∀ x ∈ A, N ⬝ᵥ x ≤ h)
    (hB : ∀ x ∈ B, h ≤ N ⬝ᵥ x) (hv : N ⬝ᵥ v ≤ 0) (ht : 0 ≤ t) :
    Disjoint (interior ((fun x => x + t • v) '' A)) (interior B) := by
  refine disjoint_interior hN (fun y hy => ?_) hB
  obtain ⟨x, hx, rfl⟩ := hy
  show N ⬝ᵥ (x + t • v) ≤ h
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  nlinarith [hA x hx, mul_nonneg ht (neg_nonneg.2 hv)]

/-- Without the body `d`, the group `S` can be translated along `v`: `v ≠ 0`, the group is not empty,
some other body is left, and every body `a` of `S` and every remaining body `b` outside `S` have a
common plane, with normal `N` out of `a`, such that `N · v ≤ 0`. -/
def moveCheck (P : List (List HS)) (n d : ℕ) (S : List ℕ) (v : ℤ × ℤ × ℤ) : Bool :=
  decide (¬ (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0)) && decide (∃ a ∈ S, a < n) &&
  decide (∃ b ∈ List.range n, b ∉ S ∧ b ≠ d) &&
  decide (∀ a ∈ S, a ≠ d ∧ ∀ b ∈ List.range n, b ∈ S ∨ b = d ∨ ∃ q ∈ P.getD a [], q.nonzero = true ∧
    (∃ s ∈ P.getD b [], s.eqb q.neg = true) ∧ q.a * v.1 + q.b * v.2.1 + q.c * v.2.2 ≤ 0)

/-- The check gives a group `G` of the bodies other than `d`, with a body other than `d` left outside,
and a vector `u ≠ 0` such that for every `t ≥ 0` the translates by `t u` of the bodies of `G` have
interiors disjoint from the interiors of the remaining bodies outside `G`. -/
theorem moves_of_check {P : List (List HS)} {n d : ℕ} {S : List ℕ} {v : ℤ × ℤ × ℤ}
    (h : moveCheck P n d S v = true) :
    ∃ (G : Set (Fin n)) (u : V), (∀ a ∈ G, a.val ≠ d) ∧ G.Nonempty ∧ (∃ b, b ∉ G ∧ b.val ≠ d) ∧ u ≠ 0 ∧
      ∀ t : ℝ, 0 ≤ t → ∀ a ∈ G, ∀ b ∉ G, b.val ≠ d →
        Disjoint (interior ((fun x => x + t • u) '' bodies P n a)) (interior (bodies P n b)) := by
  simp only [moveCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv, a0, ha0, ha0n⟩, b0, hb0r, hb0S, hb0d⟩, hall⟩ := h
  refine ⟨{a | a.val ∈ S}, ![(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ)], fun a ha => (hall a.val ha).1,
    ⟨⟨a0, ha0n⟩, ha0⟩, ⟨⟨b0, List.mem_range.1 hb0r⟩, hb0S, hb0d⟩, ?_, ?_⟩
  · intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    have h2 := congrFun hu 2
    simp at h0 h1 h2
    exact hv ⟨h0, h1, h2⟩
  · intro t ht a ha b hb hbd
    obtain ⟨-, hab⟩ := hall a.val ha
    rcases hab b.val (List.mem_range.2 b.2) with h1 | h1 | ⟨q, hq, hq0, ⟨s, hs, hsq⟩, hqv⟩
    · exact absurd h1 hb
    · exact absurd h1 hbd
    · rw [HS.eqb_iff] at hsq
      refine translate_disjoint (N := q.vec) (h := q.h) (HS.vec_ne hq0) (fun x hx => hx q hq)
        (fun x hx => ?_) ?_ ht
      · have := hx _ hs
        rw [hsq, HS.vec_neg, neg_dotProduct] at this
        simp only [HS.neg, Int.cast_neg] at this; linarith
      · rw [dot3]
        simp only [HS.vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact_mod_cast hqv
