```lean
noncomputable section

variable {K L V : Type} [Field K] [Field L] [Algebra K L]

def rsCoord (u : L →ₗ[K] K) (p : MvPolynomial V L) : MvPolynomial V K :=
  ∑ m ∈ p.support, monomial m (u (p.coeff m))

theorem rsCoord_coeff (u : L →ₗ[K] K) (p : MvPolynomial V L) (m : V →₀ ℕ) :
    (rsCoord u p).coeff m = u (p.coeff m) := by
  classical
  by_cases hm : m ∈ p.support
  · simp [rsCoord, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hm]
  · have hz : p.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    simp [rsCoord, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hm, hz]

theorem rsCoord_add (u : L →ₗ[K] K) (p q : MvPolynomial V L) :
    rsCoord u (p+q) = rsCoord u p + rsCoord u q := by
  ext m
  simp [rsCoord_coeff]

theorem rsCoord_sum {J : Type} (u : L →ₗ[K] K) (t : Finset J)
    (p : J → MvPolynomial V L) :
    rsCoord u (∑ j ∈ t, p j) = ∑ j ∈ t, rsCoord u (p j) := by
  ext m
  simp [rsCoord_coeff, MvPolynomial.coeff_sum]

abbrev rsLift (L : Type) [Field L] [Algebra K L] (p : MvPolynomial V K) :
    MvPolynomial V L := MvPolynomial.map (algebraMap K L) p

theorem rsCoord_scaledLift (u : L →ₗ[K] K) (a : L) (p : MvPolynomial V K) :
    rsCoord u (C a * rsLift L p) = C (u a) * p := by
  ext m
  simp only [rsCoord_coeff, MvPolynomial.coeff_C_mul, rsLift, MvPolynomial.coeff_map]
  rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

variable {I : Type} [Fintype I]

def rsRebuild (b : Module.Basis I K L) (v : I → MvPolynomial V K) :
    MvPolynomial V L := ∑ i, C (b i) * rsLift L (v i)

theorem rsRebuild_coords (b : Module.Basis I K L) (p : MvPolynomial V L) :
    rsRebuild b (fun i => rsCoord (b.coord i) p) = p := by
  ext m
  simp only [rsRebuild, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    rsLift, MvPolynomial.coeff_map, rsCoord_coeff]
  simpa only [Module.Basis.coord_apply, Algebra.smul_def, mul_comm] using b.sum_repr (p.coeff m)

theorem rsCoord_rebuild (b : Module.Basis I K L) (i : I) (v : I → MvPolynomial V K) :
    rsCoord (b.coord i) (rsRebuild b v) = v i := by
  classical
  simp [rsRebuild, rsCoord_sum, rsCoord_scaledLift, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, apply_ite]

theorem rsCoord_mul (b : Module.Basis I K L) (u : L →ₗ[K] K) (p q : MvPolynomial V L) :
    rsCoord u (p*q) = ∑ i, ∑ j,
      C (u (b i * b j)) * (rsCoord (b.coord i) p * rsCoord (b.coord j) q) := by
  let v := fun i => rsCoord (b.coord i) p
  let w := fun i => rsCoord (b.coord i) q
  calc
    _ = rsCoord u (rsRebuild b v * rsRebuild b w) := by
      rw [show rsRebuild b v = p from rsRebuild_coords b p,
          show rsRebuild b w = q from rsRebuild_coords b q]
    _ = _ := by
      simp only [rsRebuild, Finset.sum_mul, Finset.mul_sum, rsCoord_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change rsCoord u ((C (b i) * rsLift L (v i)) * (C (b j) * rsLift L (w j))) =
        C (u (b i * b j)) * (v i * w j)
      convert rsCoord_scaledLift u (b i * b j) (v i * w j) using 2 <;>
        simp only [rsLift, map_mul] <;> ring

def rsBits {R : Type} [CommSemiring R] {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem rsBits_lift {r : ℕ} (e : Fin r → Bool) (p : MvPolynomial (V ⊕ Fin r) K) :
    rsBits e (rsLift L p) = rsLift L (rsBits e p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rsBits, rsLift]
  | add p q hp hq => simpa only [rsLift, map_add, hp, hq]
  | mul_X p v hp =>
    cases v with
    | inl v => simpa [rsBits, rsLift] using congrArg (· * X v) hp
    | inr j => cases hj : e j <;> simp_all [rsBits, rsLift]

theorem rsBits_rebuild (b : Module.Basis I K L) {r : ℕ} (e : Fin r → Bool)
    (v : I → MvPolynomial (V ⊕ Fin r) K) :
    rsBits e (rsRebuild b v) = rsRebuild b (fun i => rsBits e (v i)) := by
  simp only [rsRebuild, map_sum, map_mul, rsBits_lift]
  simp [rsBits]

theorem rsCoord_boolean_sum (b : Module.Basis I K L) (i : I) {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) L) :
    rsCoord (b.coord i) (∑ e : Fin r → Bool, rsBits e p) =
      ∑ e : Fin r → Bool, rsBits e (rsCoord (b.coord i) p) := by
  rw [rsCoord_sum]
  apply Finset.sum_congr rfl
  intro e _
  conv_lhs => rw [← rsRebuild_coords b p, rsBits_rebuild, rsCoord_rebuild]

#check MvPolynomial.totalDegree
#check MvPolynomial.totalDegree_le_iff
#check MvPolynomial.totalDegree_map_le
#check MvPolynomial.mem_support_iff
#check Module.Basis.coord_apply
end
```
