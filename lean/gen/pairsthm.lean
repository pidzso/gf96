/-! ## The eight bodies: which pairs touch, and the removal of a body -/

theorem touch8_check : touch8.all (fun r => r.check planes8 8 (2 ^ r.i)) = true := by decide +kernel

theorem pairs8_check : (List.range 8).all (fun i => (List.range 8).all fun j =>
    pairOK planes8 touch8 apart8 i j) = true := by decide +kernel

theorem moves8_check : (List.range 8).all (fun d => moveCheck planes8 8 d
    (moves8.getD d ([], 0, 0, 0)).1 (moves8.getD d ([], 0, 0, 0)).2) = true := by decide +kernel

/-- **The list `touch8` holds 20 different pairs `i < j` of the eight bodies.** -/
theorem eight_touch_count : touch8.length = 20 ∧ (touch8.map fun r => (r.i, r.j)).Nodup ∧
    ∀ r ∈ touch8, r.i < r.j ∧ r.j < 8 := by decide +kernel

/-- **The two bodies of each of the 20 pairs of `touch8` share a disc.** -/
theorem eight_touch {r : Row} (hr : r ∈ touch8) : ∃ N p : V, ∃ ρ > 0, N ≠ 0 ∧ disc N p ρ ⊆
    bodies planes8 8 (Fin.ofNat 8 r.i) ∩ bodies planes8 8 (Fin.ofNat 8 r.j) :=
  touch_of_check (n := 7) (List.all_eq_true.1 touch8_check r hr)

/-- **The two bodies of every other pair have no common point.** -/
theorem eight_apart {i j : Fin 8} (hij : i < j) (hT : ∀ r ∈ touch8, ¬ (r.i = i.val ∧ r.j = j.val)) :
    bodies planes8 8 i ∩ bodies planes8 8 j = ∅ :=
  apart_of_pairOK (List.all_eq_true.1 (List.all_eq_true.1 pairs8_check i (List.mem_range.2 i.2)) j
    (List.mem_range.2 j.2)) hij hT

/-- **If any one of the eight bodies is removed, some group of the other seven can be translated to
infinity.** For every body `d` there are a group `G` of other bodies, with a body other than `d` left
outside, and a vector `u ≠ 0` such that for every `t ≥ 0` the translates by `t u` of the bodies of `G`
have interiors disjoint from the interiors of the remaining bodies outside `G`. -/
theorem eight_minus_one (d : Fin 8) :
    ∃ (G : Set (Fin 8)) (u : V), (∀ a ∈ G, a.val ≠ d.val) ∧ G.Nonempty ∧ (∃ b, b ∉ G ∧ b.val ≠ d.val) ∧
      u ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → ∀ a ∈ G, ∀ b ∉ G, b.val ≠ d.val →
        Disjoint (interior ((fun x => x + t • u) '' bodies planes8 8 a)) (interior (bodies planes8 8 b)) :=
  moves_of_check (List.all_eq_true.1 moves8_check d (List.mem_range.2 d.2))

/-! ## The nine bodies: which pairs touch -/

theorem touch9_check : touch9.all (fun r => r.check planes9 9 (2 ^ r.i)) = true := by decide +kernel

theorem pairs9_check : (List.range 9).all (fun i => (List.range 9).all fun j =>
    pairOK planes9 touch9 apart9 i j) = true := by decide +kernel

/-- **The list `touch9` holds 24 different pairs `i < j` of the nine bodies.** -/
theorem nine_touch_count : touch9.length = 24 ∧ (touch9.map fun r => (r.i, r.j)).Nodup ∧
    ∀ r ∈ touch9, r.i < r.j ∧ r.j < 9 := by decide +kernel

/-- **The two bodies of each of the 24 pairs of `touch9` share a disc.** -/
theorem nine_touch {r : Row} (hr : r ∈ touch9) : ∃ N p : V, ∃ ρ > 0, N ≠ 0 ∧ disc N p ρ ⊆
    bodies planes9 9 (Fin.ofNat 9 r.i) ∩ bodies planes9 9 (Fin.ofNat 9 r.j) :=
  touch_of_check (n := 8) (List.all_eq_true.1 touch9_check r hr)

/-- **The two bodies of every other pair have no common point.** -/
theorem nine_apart {i j : Fin 9} (hij : i < j) (hT : ∀ r ∈ touch9, ¬ (r.i = i.val ∧ r.j = j.val)) :
    bodies planes9 9 i ∩ bodies planes9 9 j = ∅ :=
  apart_of_pairOK (List.all_eq_true.1 (List.all_eq_true.1 pairs9_check i (List.mem_range.2 i.2)) j
    (List.mem_range.2 j.2)) hij hT
