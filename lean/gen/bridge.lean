/-! ## Polytopes with integer data, and the integer check -/

/-- The half-space `a x + b y + c z ≤ h` with integer entries. -/
structure HS where
  a : ℤ
  b : ℤ
  c : ℤ
  h : ℤ

/-- The outward normal of a half-space. -/
def HS.vec (q : HS) : V := ![(q.a : ℝ), (q.b : ℝ), (q.c : ℝ)]

/-- The intersection of finitely many half-spaces. -/
def poly (L : List HS) : Set V := {x | ∀ q ∈ L, q.vec ⬝ᵥ x ≤ (q.h : ℝ)}

/-- The bodies given by a list of lists of half-spaces. -/
def bodies (P : List (List HS)) (n : ℕ) : Fin n → Set V := fun i => poly (P.getD i [])

/-- One line of a certificate: the body `i` in the group, the body `j` outside it, the number `k` of
the half-space of `i` whose plane is used, the weight `w`, and `w` times the mark, `(x, y, z)`. -/
structure Row where
  i : ℕ
  j : ℕ
  k : ℕ
  w : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

def HS.eqb (q r : HS) : Bool :=
  decide (q.a = r.a) && decide (q.b = r.b) && decide (q.c = r.c) && decide (q.h = r.h)

def HS.neg (q : HS) : HS := ⟨-q.a, -q.b, -q.c, -q.h⟩

def HS.nonzero (q : HS) : Bool := !(decide (q.a = 0) && decide (q.b = 0) && decide (q.c = 0))

/-- `(x, y, z) / w` is strictly inside the half-space. -/
def HS.strict (q : HS) (w x y z : ℤ) : Bool := decide (q.a * x + q.b * y + q.c * z < q.h * w)

def Row.plane (P : List (List HS)) (r : Row) : HS := (P.getD r.i []).getD r.k ⟨0, 0, 0, 0⟩

def Row.check (P : List (List HS)) (n m : ℕ) (r : Row) : Bool :=
  let A := P.getD r.i []
  let B := P.getD r.j []
  let q := r.plane P
  decide (r.i < n) && decide (r.j < n) && m.testBit r.i && !m.testBit r.j && decide (r.k < A.length) &&
  q.nonzero && B.any (fun s => s.eqb q.neg) && decide (0 < r.w) &&
  decide (q.a * r.x + q.b * r.y + q.c * r.z = q.h * r.w) &&
  A.all (fun s => s.eqb q || s.strict r.w r.x r.y r.z) &&
  B.all (fun s => s.eqb q.neg || s.strict r.w r.x r.y r.z)

/-- The sum of an integer expression over the rows is 0. -/
def sumZero (P : List (List HS)) (R : List Row) (f : HS → Row → ℤ) : Bool :=
  decide ((R.map fun r => f (r.plane P) r).sum = 0)

def det3 (p q r : HS) : ℤ :=
  p.a * (q.b * r.c - q.c * r.b) - p.b * (q.a * r.c - q.c * r.a) + p.c * (q.a * r.b - q.b * r.a)

def spanCheck (Q : List HS) : Bool :=
  Q.any fun p => Q.any fun q => Q.any fun r => !decide (det3 p q r = 0)

/-- The rows `R` are a certificate of the group of the bodies `i` with bit `i` of `m` set. -/
def splitCheck (P : List (List HS)) (n m : ℕ) (R : List Row) : Bool :=
  R.all (fun r => r.check P n m) &&
  sumZero P R (fun q r => r.w * q.a) && sumZero P R (fun q r => r.w * q.b) &&
  sumZero P R (fun q r => r.w * q.c) &&
  sumZero P R (fun q r => r.y * q.c - r.z * q.b) && sumZero P R (fun q r => r.z * q.a - r.x * q.c) &&
  sumZero P R (fun q r => r.x * q.b - r.y * q.a) &&
  spanCheck (R.map fun r => r.plane P)

def splitsCheck (P : List (List HS)) (n : ℕ) : ℕ → List (List Row) → Bool
  | _, [] => true
  | m, R :: C => splitCheck P n m R && splitsCheck P n (m + 1) C

/-- `(x, y, z) / w` is an interior point of the polytope. -/
def innerCheck (L : List HS) (t : ℤ × ℤ × ℤ × ℤ) : Bool :=
  decide (0 < t.1) && L.all fun q => q.nonzero && q.strict t.1 t.2.1 t.2.2.1 t.2.2.2

/-- The bodies `i` and `j` have a common plane, with the bodies on different sides. -/
def pairCheck (P : List (List HS)) (i j : ℕ) : Bool :=
  decide (i = j) || (P.getD i []).any fun q => q.nonzero && (P.getD j []).any fun s => s.eqb q.neg

/-- The integer check of `n + 1` bodies: an interior point of each body and a separating plane for each
pair. -/
def bodiesCheck (n : ℕ) (P : List (List HS)) (I : List (ℤ × ℤ × ℤ × ℤ)) : Bool :=
  decide (0 < n) && (List.range (n + 1)).all (fun i => innerCheck (P.getD i []) (I.getD i (0, 0, 0, 0))) &&
  (List.range (n + 1)).all (fun i => (List.range (n + 1)).all fun j => pairCheck P i j)

theorem HS.eqb_iff {q r : HS} : q.eqb r = true ↔ q = r := by
  cases q; cases r; simp [HS.eqb, and_assoc]

theorem HS.vec_neg (q : HS) : q.neg.vec = -q.vec := by
  ext i; fin_cases i <;> simp [HS.vec, HS.neg]

theorem HS.vec_ne {q : HS} (h : q.nonzero = true) : q.vec ≠ 0 := by
  intro h0
  have h1 := congrFun h0 0
  have h2 := congrFun h0 1
  have h3 := congrFun h0 2
  simp [HS.vec] at h1 h2 h3
  simp [HS.nonzero, h1, h2, h3] at h

/-- The point `(x, y, z) / w`. -/
noncomputable def ptOf (w x y z : ℤ) : V := ![(x : ℝ) / w, (y : ℝ) / w, (z : ℝ) / w]

theorem dot_ptOf (q : HS) {w : ℤ} (hw : 0 < w) (x y z : ℤ) :
    q.vec ⬝ᵥ ptOf w x y z * w = ((q.a * x + q.b * y + q.c * z : ℤ) : ℝ) := by
  have : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [dot3]; simp [HS.vec, ptOf]; field_simp

theorem dot_ptOf_eq (q : HS) {w x y z : ℤ} (hw : 0 < w)
    (h : q.a * x + q.b * y + q.c * z = q.h * w) : q.vec ⬝ᵥ ptOf w x y z = q.h := by
  have h1 := dot_ptOf q hw x y z
  have h2 : (0 : ℝ) < w := by exact_mod_cast hw
  rw [h] at h1; push_cast at h1
  exact mul_right_cancel₀ h2.ne' h1

theorem dot_ptOf_lt (q : HS) {w x y z : ℤ} (hw : 0 < w)
    (h : q.strict w x y z = true) : q.vec ⬝ᵥ ptOf w x y z < q.h := by
  have h1 := dot_ptOf q hw x y z
  have h2 : (0 : ℝ) < w := by exact_mod_cast hw
  have h3 : ((q.a * x + q.b * y + q.c * z : ℤ) : ℝ) < ((q.h * w : ℤ) : ℝ) := by
    exact_mod_cast of_decide_eq_true h
  rw [← h1] at h3; push_cast at h3
  exact lt_of_mul_lt_mul_right h3 h2.le

theorem isClosed_poly (L : List HS) : IsClosed (poly L) := by
  have : poly L = ⋂ q ∈ L, {x : V | q.vec ⬝ᵥ x ≤ (q.h : ℝ)} := by ext x; simp [poly]
  rw [this]
  exact isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_half _ _

theorem convex_poly (L : List HS) : Convex ℝ (poly L) := by
  have : poly L = ⋂ q ∈ L, {x : V | q.vec ⬝ᵥ x ≤ (q.h : ℝ)} := by ext x; simp [poly]
  rw [this]
  exact convex_iInter₂ fun q _ => convex_half _ _

theorem isOpen_strict (L : List HS) : IsOpen {x : V | ∀ q ∈ L, q.vec ⬝ᵥ x < (q.h : ℝ)} := by
  induction L with
  | nil => simp
  | cons q l ih =>
    have : {x : V | ∀ s ∈ q :: l, s.vec ⬝ᵥ x < (s.h : ℝ)} =
        {x : V | q.vec ⬝ᵥ x < (q.h : ℝ)} ∩ {x : V | ∀ s ∈ l, s.vec ⬝ᵥ x < (s.h : ℝ)} := by
      ext x; simp
    rw [this]; exact (isOpen_lt_half _ _).inter ih

theorem mem_interior_poly {L : List HS} {x : V} (h : ∀ q ∈ L, q.vec ⬝ᵥ x < (q.h : ℝ)) :
    x ∈ interior (poly L) :=
  by
  refine interior_maximal ?_ (isOpen_strict L) h
  intro y hy q hq
  exact (hy q hq).le

/-- A point of the plane of `q` that is strictly inside the other half-spaces of both polytopes is the
centre of a disc in both. -/
theorem disc_of_strict {A B : List HS} {q : HS} {p : V} (hp : q.vec ⬝ᵥ p = q.h)
    (hA : ∀ s ∈ A, s = q ∨ s.vec ⬝ᵥ p < (s.h : ℝ))
    (hB : ∀ s ∈ B, s = q.neg ∨ s.vec ⬝ᵥ p < (s.h : ℝ)) :
    ∃ r > 0, disc q.vec p r ⊆ poly A ∩ poly B := by
  classical
  let O : List HS := (A.filter fun s => !s.eqb q) ++ (B.filter fun s => !s.eqb q.neg)
  obtain ⟨r, hr, h⟩ := exists_disc_subset (isOpen_strict O) (p := p) (by
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hs
      rcases hA s h1 with h3 | h3
      · rw [HS.eqb_iff.2 h3] at h2; simp at h2
      · exact h3
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hs
      rcases hB s h1 with h3 | h3
      · rw [HS.eqb_iff.2 h3] at h2; simp at h2
      · exact h3) q.vec
  refine ⟨r, hr, fun x hx => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · by_cases h3 : s = q
    · rw [h3, hx.1, hp]
    · refine (h hx s (List.mem_append.2 (Or.inl (List.mem_filter.2 ⟨hs, ?_⟩)))).le
      simpa [← HS.eqb_iff] using h3
  · by_cases h3 : s = q.neg
    · rw [h3, HS.vec_neg, neg_dotProduct, hx.1, hp]; simp [HS.neg]
    · refine (h hx s (List.mem_append.2 (Or.inr (List.mem_filter.2 ⟨hs, ?_⟩)))).le
      simpa [← HS.eqb_iff] using h3

/-- The geometric contact of a row. -/
noncomputable def Row.toContact (P : List (List HS)) (n : ℕ) (r : Row) : Contact (Fin (n + 1)) :=
  ⟨Fin.ofNat (n + 1) r.i, Fin.ofNat (n + 1) r.j, (r.plane P).vec, ptOf r.w r.x r.y r.z, r.w⟩

theorem Row.valid_of_check {P : List (List HS)} {n m : ℕ} {r : Row}
    (h : r.check P (n + 1) m = true) :
    0 < r.w ∧ (r.toContact P n).Valid (bodies P (n + 1)) {i | m.testBit i = true} := by
  simp only [Row.check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_true,
    List.all_eq_true, Bool.or_eq_true, HS.eqb_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hbi⟩, hbj⟩, hk⟩, hq⟩, ⟨s, hs, rfl⟩⟩, hw⟩, hp⟩, hA⟩, hB⟩ := h
  have hi' : (r.i % (n + 1)) = r.i := Nat.mod_eq_of_lt hi
  have hj' : (r.j % (n + 1)) = r.j := Nat.mod_eq_of_lt hj
  have hqA : r.plane P ∈ P.getD r.i [] := by
    unfold Row.plane
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have hpl := dot_ptOf_eq (r.plane P) hw hp
  refine ⟨hw, ?_, ?_, HS.vec_ne hq, ?_, ?_, ?_, ?_⟩
  · simpa [Row.toContact, Fin.ofNat, hi'] using hbi
  · simpa [Row.toContact, Fin.ofNat, hj'] using hbj
  · simpa [Row.toContact] using hw
  · intro x hx
    simp only [Row.toContact, bodies, Fin.ofNat, hi'] at hx ⊢
    rw [hpl]; exact hx _ hqA
  · intro x hx
    simp only [Row.toContact, bodies, Fin.ofNat, hj'] at hx ⊢
    have := hx _ hs
    rw [HS.vec_neg, neg_dotProduct] at this
    rw [hpl]; simp only [HS.neg, Int.cast_neg] at this; linarith
  · simp only [Row.toContact, bodies, Fin.ofNat, hi', hj']
    exact disc_of_strict hpl (fun s hs => (hA s hs).imp id (dot_ptOf_lt s hw))
      (fun s hs => (hB s hs).imp id (dot_ptOf_lt s hw))

theorem vecsum_zero {α : Type*} (L : List α) (f : α → V) (g : Fin 3 → α → ℤ)
    (hf : ∀ c ∈ L, ∀ i, f c i = (g i c : ℝ)) (h : ∀ i, (L.map (g i)).sum = 0) :
    (L.map f).sum = 0 := by
  have key : ∀ M : List α, (∀ c ∈ M, ∀ i, f c i = (g i c : ℝ)) → ∀ i,
      (M.map f).sum i = (((M.map (g i)).sum : ℤ) : ℝ) := by
    intro M
    induction M with
    | nil => intro _ i; simp
    | cons a l ih =>
      intro hM i
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, Int.cast_add]
      rw [ih (fun c hc => hM c (List.mem_cons_of_mem _ hc)) i, hM a (List.mem_cons_self ..) i]
  ext i
  rw [key L hf i, h i]; simp

theorem span_of_det {T : Set V} {p q r : HS} (hp : p.vec ∈ T) (hq : q.vec ∈ T) (hr : r.vec ∈ T)
    (h : det3 p q r ≠ 0) : Submodule.span ℝ T = ⊤ := by
  have hd : ((det3 p q r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h
  rw [eq_top_iff]
  intro v _
  have hp' := Submodule.subset_span (R := ℝ) hp
  have hq' := Submodule.subset_span (R := ℝ) hq
  have hr' := Submodule.subset_span (R := ℝ) hr
  let D : ℝ := ((det3 p q r : ℤ) : ℝ)
  have : v = ((v ⬝ᵥ (q.vec ⨯₃ r.vec)) / D) • p.vec + ((v ⬝ᵥ (r.vec ⨯₃ p.vec)) / D) • q.vec +
      ((v ⬝ᵥ (p.vec ⨯₃ q.vec)) / D) • r.vec := by
    have hD : D ≠ 0 := hd
    have hD' : D = (p.a * (q.b * r.c - q.c * r.b) - p.b * (q.a * r.c - q.c * r.a) +
      p.c * (q.a * r.b - q.b * r.a) : ℝ) := by simp only [D, det3]; push_cast; ring
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
      eq_div_iff hD, hD']
    simp only [dot3]
    fin_cases i <;> simp [cross_apply, HS.vec] <;> ring
  rw [this]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hp')
    (Submodule.smul_mem _ _ hq')) (Submodule.smul_mem _ _ hr')

theorem hasCertificate_of_splitCheck {P : List (List HS)} {n m : ℕ} {R : List Row}
    (h : splitCheck P (n + 1) m R = true) :
    HasCertificate (bodies P (n + 1)) {i | m.testBit i = true} := by
  simp only [splitCheck, Bool.and_eq_true, List.all_eq_true, sumZero, decide_eq_true_eq, spanCheck,
    List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, p, ⟨rp, hrp, rfl⟩, q, ⟨rq, hrq, rfl⟩, r,
    ⟨rr, hrr, rfl⟩, h8⟩ := h
  refine ⟨R.map (Row.toContact P n), ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    exact (Row.valid_of_check (h1 r hr)).2
  · rw [List.map_map]
    refine vecsum_zero R _ ![fun r => r.w * (r.plane P).a, fun r => r.w * (r.plane P).b,
      fun r => r.w * (r.plane P).c] ?_ ?_
    · intro r _ i
      fin_cases i <;> simp [Row.toContact, HS.vec]
    · intro i; fin_cases i <;> assumption
  · rw [List.map_map]
    refine vecsum_zero R _ ![fun r => r.y * (r.plane P).c - r.z * (r.plane P).b,
      fun r => r.z * (r.plane P).a - r.x * (r.plane P).c,
      fun r => r.x * (r.plane P).b - r.y * (r.plane P).a] ?_ ?_
    · intro r hr i
      have hw : (r.w : ℝ) ≠ 0 := by exact_mod_cast (Row.valid_of_check (h1 r hr)).1.ne'
      fin_cases i <;> simp [Row.toContact, HS.vec, ptOf, cross_apply] <;> field_simp
    · intro i; fin_cases i <;> assumption
  · have hm : ∀ r ∈ R, (r.plane P).vec ∈
        {N : V | ∃ c ∈ R.map (Row.toContact P n), c.N = N} :=
      fun r hr => ⟨r.toContact P n, List.mem_map_of_mem hr, rfl⟩
    exact span_of_det (hm rp hrp) (hm rq hrq) (hm rr hrr) h8

theorem splitsCheck_get {P : List (List HS)} {n : ℕ} : ∀ (C : List (List Row)) (m : ℕ),
    splitsCheck P n m C = true → ∀ k, k < C.length → ∃ R, splitCheck P n (m + k) R = true
  | [], _, _, k, hk => by simp at hk
  | R :: C, m, h, k, hk => by
    simp only [splitsCheck, Bool.and_eq_true] at h
    cases k with
    | zero => exact ⟨R, h.1⟩
    | succ k =>
      obtain ⟨R', h'⟩ := splitsCheck_get C (m + 1) h.2 k (by simpa using hk)
      exact ⟨R', by rwa [show m + (k + 1) = m + 1 + k by ring]⟩

/-- Blocks of certificates can be checked one by one. -/
theorem splitsCheck_append {P : List (List HS)} {n k : ℕ} {D : List (List Row)}
    (h' : splitsCheck P n k D = true) : ∀ (C : List (List Row)) (m : ℕ), splitsCheck P n m C = true →
      m + C.length = k → splitsCheck P n m (C ++ D) = true
  | [], m, _, hk => by
    have : m = k := by simpa using hk
    rw [this, List.nil_append]; exact h'
  | R :: C, m, h, hk => by
    simp only [splitsCheck, Bool.and_eq_true, List.cons_append] at h ⊢
    exact ⟨h.1, splitsCheck_append h' C (m + 1) h.2 (by rw [List.length_cons] at hk; omega)⟩

/-- A closed set that has a certificate as a single body is bounded, hence compact: no point can go
far against normals that span and have a positive relation. -/
theorem isCompact_of_certificate {ι : Type*} {B : ι → Set V} {i : ι} (hc : IsClosed (B i))
    (h : HasCertificate B {i}) : IsCompact (B i) := by
  obtain ⟨L, h1, h2, -, h4⟩ := h
  have hai : ∀ c ∈ L, c.a = i := fun c hc => (h1 c hc).a_mem
  have hsum : ∀ (M : List (Contact ι)) (x : V), (M.map fun c => c.w * (c.N ⬝ᵥ c.p - c.N ⬝ᵥ x)).sum =
      (M.map fun c => c.w * (c.N ⬝ᵥ c.p)).sum - (M.map fun c => c.w • c.N).sum ⬝ᵥ x := by
    intro M x
    induction M with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have key : ∀ u : V, ∃ C : ℝ, ∀ x ∈ B i, |u ⬝ᵥ x| ≤ C := by
    intro u
    have hu : u ∈ Submodule.span ℝ {N : V | ∃ c ∈ L, c.N = N} := h4 ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem N hN =>
      obtain ⟨c, hcL, rfl⟩ := hN
      have hw := (h1 c hcL).weight_pos
      set K := (L.map fun c => c.w * (c.N ⬝ᵥ c.p)).sum with hK
      refine ⟨|c.N ⬝ᵥ c.p| + K / c.w, fun x hx => ?_⟩
      have h5 : c.N ⬝ᵥ x ≤ c.N ⬝ᵥ c.p := (h1 c hcL).a_side x (hai c hcL ▸ hx)
      have h6 : c.w * (c.N ⬝ᵥ c.p - c.N ⬝ᵥ x) ≤ K := by
        have h7 := hsum L x
        rw [h2, zero_dotProduct, sub_zero, ← hK] at h7
        rw [← h7]
        refine List.single_le_sum ?_ _ (List.mem_map_of_mem hcL)
        intro y hy
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
        exact mul_nonneg (h1 d hd).weight_pos.le
          (sub_nonneg.2 ((h1 d hd).a_side x (hai d hd ▸ hx)))
      have h8 : c.N ⬝ᵥ c.p - c.N ⬝ᵥ x ≤ K / c.w := by rw [le_div_iff₀ hw]; linarith
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (c.N ⬝ᵥ c.p)]
      · linarith [le_abs_self (c.N ⬝ᵥ c.p), sub_nonneg.2 h5]
    | zero => exact ⟨0, fun x _ => by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨C, hC⟩ := hu
      obtain ⟨D, hD⟩ := hv
      refine ⟨C + D, fun x hx => ?_⟩
      rw [add_dotProduct]
      exact (abs_add_le _ _).trans (add_le_add (hC x hx) (hD x hx))
    | smul t u _ hu =>
      obtain ⟨C, hC⟩ := hu
      refine ⟨|t| * C, fun x hx => ?_⟩
      rw [smul_dotProduct, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg t)
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  rw [isBounded_iff_forall_norm_le]
  obtain ⟨C0, h0⟩ := key ![1, 0, 0]
  obtain ⟨C1, h1'⟩ := key ![0, 1, 0]
  obtain ⟨C2, h2'⟩ := key ![0, 0, 1]
  refine ⟨max (max |C0| |C1|) |C2|, fun x hx => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have a0 := (h0 x hx).trans (le_abs_self C0)
  have a1 := (h1' x hx).trans (le_abs_self C1)
  have a2 := (h2' x hx).trans (le_abs_self C2)
  simp only [dot3] at a0 a1 a2
  simp at a0 a1 a2
  fin_cases j
  · simp [a0]
  · simp [a1]
  · simp [a2]

theorem interior_of_innerCheck {L : List HS} {t : ℤ × ℤ × ℤ × ℤ} (h : innerCheck L t = true) :
    ptOf t.1 t.2.1 t.2.2.1 t.2.2.2 ∈ interior (poly L) := by
  simp only [innerCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact mem_interior_poly fun q hq => dot_ptOf_lt q h.1 (h.2 q hq).2

theorem disjoint_of_pairCheck {P : List (List HS)} {n : ℕ} {i j : Fin n} (h : pairCheck P i j = true)
    (hij : i ≠ j) : Disjoint (interior (bodies P n i)) (interior (bodies P n j)) := by
  simp only [pairCheck, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    HS.eqb_iff] at h
  rcases h with h | ⟨q, hq, hq0, s, hs, rfl⟩
  · exact absurd (Fin.ext h) hij
  · refine disjoint_interior (HS.vec_ne hq0) (fun x hx => hx q hq) (fun x hx => ?_)
    have := hx _ hs
    rw [HS.vec_neg, neg_dotProduct] at this
    simp only [HS.neg, Int.cast_neg] at this; linarith

/-- The bridge: the integer checks of the bodies and of the certificates of the masks `1, ..., 2 ^ n - 1`
imply that the polytopes form a lock. -/
theorem isLock_of_checks {n : ℕ} {P : List (List HS)} {I : List (ℤ × ℤ × ℤ × ℤ)}
    {C : List (List Row)} (h : bodiesCheck n P I = true) (hC : C.length = 2 ^ n - 1)
    (hS : splitsCheck P (n + 1) 1 C = true) : IsLock (bodies P (n + 1)) := by
  simp only [bodiesCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hI⟩, hP⟩ := h
  -- certificates for the groups without the last body
  have h1 : ∀ S : Set (Fin (n + 1)), S.Nonempty → Fin.last n ∉ S →
      HasCertificate (bodies P (n + 1)) S := by
    classical
    intro S hne hl
    let m := Nat.ofBits fun i : Fin (n + 1) => decide (i ∈ S)
    have hbit : ∀ i : Fin (n + 1), m.testBit i = true ↔ i ∈ S := by
      intro i
      rw [Nat.testBit_ofBits_lt _ _ i.2]; simp
    have hm : m < 2 ^ n := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rcases Nat.lt_or_ge i (n + 1) with h2 | h2
      · have h3 : i = n := by omega
        subst h3
        have := (hbit (Fin.last i)).not.2 hl
        simpa using this
      · exact Nat.testBit_ofBits_ge _ _ h2
    have hm0 : 0 < m := by
      obtain ⟨i, hi⟩ := hne
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · have := (hbit i).2 hi
        rw [h0] at this; simp at this
      · exact h0
    obtain ⟨R, hR⟩ := splitsCheck_get C 1 hS (m - 1) (by omega)
    rw [show 1 + (m - 1) = m by omega] at hR
    have h2 := hasCertificate_of_splitCheck hR
    have h3 : {i : Fin (n + 1) | m.testBit i = true} = S := by ext i; exact hbit i
    rwa [h3] at h2
  have h2 : ∀ S : Set (Fin (n + 1)), S.Nonempty → Sᶜ.Nonempty →
      HasCertificate (bodies P (n + 1)) S := by
    intro S hS1 hS2
    by_cases hl : Fin.last n ∈ S
    · simpa using (h1 Sᶜ hS2 (by simpa using hl)).compl
    · exact h1 S hS1 hl
  have hint : ∀ i : Fin (n + 1), (interior (bodies P (n + 1) i)).Nonempty :=
    fun i => ⟨_, interior_of_innerCheck (hI i i.2)⟩
  refine ⟨⟨fun i => ⟨convex_poly _, ?_, hint i⟩, fun i j hij => ?_⟩, h2⟩
  · refine isCompact_of_certificate (isClosed_poly _) ?_
    refine h2 _ (singleton_nonempty i) ?_
    have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, by simpa using hj⟩
  · exact disjoint_of_pairCheck (hP i i.2 j j.2) hij
