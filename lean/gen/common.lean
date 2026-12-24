/-! ## Bodies, contacts, certificates, locks -/

/-- Points and vectors of 3-space, in coordinates. `x ⬝ᵥ y` is the scalar product, `x ⨯₃ y` the
vector product. -/
abbrev V : Type := Fin 3 → ℝ

/-- A body: a compact convex set with non-empty interior. -/
structure IsBody (K : Set V) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  interior_nonempty : (interior K).Nonempty

/-- A configuration: bodies with pairwise disjoint interiors (touching is allowed). -/
structure IsConfiguration {ι : Type*} (B : ι → Set V) : Prop where
  body : ∀ i, IsBody (B i)
  disjoint : ∀ i j, i ≠ j → Disjoint (interior (B i)) (interior (B j))

/-- The open round disc of radius `r` about `p` in the plane through `p` with normal `N`. -/
def disc (N p : V) (r : ℝ) : Set V :=
  {x | N ⬝ᵥ x = N ⬝ᵥ p ∧ (x - p) ⬝ᵥ (x - p) < r ^ 2}

/-- The data of a contact: two bodies, a normal, a mark, a weight. -/
structure Contact (ι : Type*) where
  a : ι
  b : ι
  N : V
  p : V
  w : ℝ

/-- A contact that crosses the split `S`, `Sᶜ`: `a` is in `S`, `b` is not, the plane through the mark
`p` with normal `N` separates them, with `N` pointing out of `a`, and `p` is the centre of a disc of
this plane that lies in both bodies. The weight is positive. -/
structure Contact.Valid {ι : Type*} (B : ι → Set V) (S : Set ι) (c : Contact ι) : Prop where
  a_mem : c.a ∈ S
  b_notMem : c.b ∉ S
  normal_ne : c.N ≠ 0
  weight_pos : 0 < c.w
  a_side : ∀ x ∈ B c.a, c.N ⬝ᵥ x ≤ c.N ⬝ᵥ c.p
  b_side : ∀ x ∈ B c.b, c.N ⬝ᵥ c.p ≤ c.N ⬝ᵥ x
  disc_subset : ∃ r > 0, disc c.N c.p r ⊆ B c.a ∩ B c.b

/-- A force balance of the split `S`, `Sᶜ`: crossing contacts with zero total force whose normals
span 3-space. -/
def HasForceBalance {ι : Type*} (B : ι → Set V) (S : Set ι) : Prop :=
  ∃ L : List (Contact ι), (∀ c ∈ L, c.Valid B S) ∧ (L.map fun c => c.w • c.N).sum = 0 ∧
    Submodule.span ℝ {N : V | ∃ c ∈ L, c.N = N} = ⊤

/-- A certificate of the split `S`, `Sᶜ`: crossing contacts with zero total force and zero total
moment whose normals span 3-space. -/
def HasCertificate {ι : Type*} (B : ι → Set V) (S : Set ι) : Prop :=
  ∃ L : List (Contact ι), (∀ c ∈ L, c.Valid B S) ∧ (L.map fun c => c.w • c.N).sum = 0 ∧
    (L.map fun c => c.w • (c.p ⨯₃ c.N)).sum = 0 ∧
    Submodule.span ℝ {N : V | ∃ c ∈ L, c.N = N} = ⊤

/-- A lock: a configuration in which every split into two non-empty groups has a certificate. -/
def IsLock {ι : Type*} (B : ι → Set V) : Prop :=
  IsConfiguration B ∧ ∀ S : Set ι, S.Nonempty → Sᶜ.Nonempty → HasCertificate B S
