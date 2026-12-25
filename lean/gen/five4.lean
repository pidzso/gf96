/-! ## From bodies to the setting -/

/-- The affine function `x ↦ N·p - N·x`. -/
def planeFn (N p : V) : V →ᵃ[ℝ] ℝ where
  toFun x := N ⬝ᵥ p - N ⬝ᵥ x
  linear :=
    { toFun := fun x => -(N ⬝ᵥ x)
      map_add' := fun x y => by rw [dotProduct_add]; ring
      map_smul' := fun t x => by rw [dotProduct_smul]; simp }
  map_vadd' := fun x v => by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_add]; ring

theorem planeFn_apply (N p x : V) : planeFn N p x = N ⬝ᵥ p - N ⬝ᵥ x := rfl
