```lean
open scoped Polynomial

private theorem se_split_operator_descent
    {k V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    (T : Module.End k V) (x : V) (p : k[X]) (hp : p ≠ 0)
    (hx : (Polynomial.aeval T p) x = 0)
    (P : V → Prop) (h0 : P 0) (step : ∀ a y, P (T y - a • y) → P y) : P x := by
  classical
  let E : k[X] →ₐ[k] Module.End k V := Polynomial.aeval T
  have eC (a : k) (y : V) : E (Polynomial.C a) y = a • y := by
    rw [show E (Polynomial.C a) = algebraMap k (Module.End k V) a from E.commutes a]
    rfl
  have eX : E Polynomial.X = T := Polynomial.aeval_X _
  have subOp (a : k) (y : V) :
      E (Polynomial.X - Polynomial.C a) y = T y - a • y := by
    rw [map_sub, eX]
    change T y - E (Polynomial.C a) y = _
    rw [eC]
  have mulOp (f g : k[X]) (y : V) : E (f*g) y = E f (E g y) := by
    rw [map_mul] <;> rfl
  have descend (s : Multiset k) : ∀ y : V,
      E ((s.map (fun a => Polynomial.X - Polynomial.C a)).prod) y = 0 → P y := by
    induction s using Multiset.induction_on with
    | empty =>
      intro y hy
      have hy0 : y = 0 := by simpa using hy
      exact hy0 ▸ h0
    | cons a s ih =>
      intro y hy
      apply step a y
      apply ih
      rwa [Multiset.map_cons, Multiset.prod_cons, mul_comm, mulOp, subOp] at hy
  change E p x = 0 at hx
  rw [(IsAlgClosed.splits p).eq_prod_roots, mulOp, eC] at hx
  exact descend p.roots x ((smul_eq_zero.mp hx).resolve_left
    (Polynomial.leadingCoeff_ne_zero.mpr hp))

theorem se_nilpotent_at_of_no_nonzero_eigenvalue
    {k V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    (T : Module.End k V) (x : V) (p : k[X]) (hp : p ≠ 0)
    (hx : (Polynomial.aeval T p) x = 0)
    (heig : ∀ (a : k) (y : V), a ≠ 0 → T y = a • y → y = 0) :
    ∃ m : ℕ, (fun y => T y)^[m] x = 0 := by
  apply se_split_operator_descent T x p hp hx
    (fun z => ∃ m : ℕ, (fun y => T y)^[m] z = 0) ⟨0, rfl⟩
  intro a y hy
  obtain ⟨m, hm⟩ := hy
  have comm (j : ℕ) :
      (fun z => T z)^[j] (T y - a • y) =
        T ((fun z => T z)^[j] y) - a • (fun z => T z)^[j] y := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_sub, map_smul,
        Function.iterate_succ_apply']
  have he := sub_eq_zero.mp ((comm m).symm.trans hm)
  by_cases ha : a = 0
  · exact ⟨m+1, by rw [Function.iterate_succ_apply']; simpa [ha] using he⟩
  · exact ⟨m, heig a _ ha he⟩

theorem se_eigenspan_at_of_no_jordan_chain
    {k V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    (T : Module.End k V) (x : V) (p : k[X]) (hp : p ≠ 0)
    (hx : (Polynomial.aeval T p) x = 0)
    (hchain : ∀ (a : k) (y : V), T (T y - a • y) = a • (T y - a • y) →
      T y - a • y = 0) :
    x ∈ Submodule.span k {y : V | ∃ a : k, T y = a • y} := by
  classical
  let S := Submodule.span k {y : V | ∃ a : k, T y = a • y}
  change x ∈ S
  apply se_split_operator_descent T x p hp hx (fun z => z ∈ S) S.zero_mem
  intro a y hy
  let L : Module.End k V := T - a • LinearMap.id
  have act (z : V) : L z = T z - a • z := rfl
  have incl : S ≤ S.map L ⊔ L.ker := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨b,hb⟩ := hz
    by_cases hba : b = a
    · have hk : z ∈ L.ker := by
        change L z = 0
        rw [act, hb, hba, sub_self]
      exact (show L.ker ≤ S.map L ⊔ L.ker from le_sup_right) hk
    · have hS : z ∈ S := Submodule.subset_span
          (show ∃ c : k, T z = c • z from ⟨b,hb⟩)
      have hm : z ∈ S.map L := by
        refine ⟨(b-a)⁻¹ • z, S.smul_mem _ hS, ?_⟩
        rw [map_smul, act, hb, ← sub_smul, smul_smul,
          inv_mul_cancel₀ (sub_ne_zero.mpr hba), one_smul]
      exact (show S.map L ≤ S.map L ⊔ L.ker from le_sup_left) hm
  obtain ⟨u, ⟨z,hz,hzu⟩, v, hv, huv⟩ := Submodule.mem_sup.mp (incl hy)
  have he : L (y-z) = v := by
    rw [map_sub, act y, ← huv, hzu]
    abel
  have hker : L v = 0 := hv
  have hh : T (T (y-z) - a • (y-z)) = a • (T (y-z) - a • (y-z)) := by
    apply sub_eq_zero.mp
    change L (L (y-z)) = 0
    rw [he, hker]
  have hz' : y-z ∈ S := Submodule.subset_span
    (show ∃ c : k, T (y-z) = c • (y-z) from ⟨a, sub_eq_zero.mp (hchain a (y-z) hh)⟩)
  simpa only [sub_add_cancel] using S.add_mem hz' hz

theorem se_finite_spectral_dichotomy
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) :
    ((∀ (a : ℂ) (y : V), a ≠ 0 → T y = a • y → y = 0) →
      ∀ x : V, ∃ m : ℕ, (fun z => T z)^[m] x = 0) ∧
    ((∀ (a : ℂ) (y : V), T (T y - a • y) = a • (T y - a • y) → T y - a • y = 0) →
      ∀ x : V, x ∈ Submodule.span ℂ {y : V | ∃ a : ℂ, T y = a • y}) := by
  have hn : T.charpoly ≠ 0 := T.charpoly_monic.ne_zero
  have he : Polynomial.aeval T T.charpoly = 0 := T.aeval_self_charpoly
  have hx (x : V) : Polynomial.aeval T T.charpoly x = 0 := by rw [he]; rfl
  exact ⟨fun h x => se_nilpotent_at_of_no_nonzero_eigenvalue T x _ hn (hx x) h,
    fun h x => se_eigenspan_at_of_no_jordan_chain T x _ hn (hx x) h⟩
```
