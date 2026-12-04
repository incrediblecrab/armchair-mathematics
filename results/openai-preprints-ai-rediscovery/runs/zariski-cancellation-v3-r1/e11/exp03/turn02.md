```lean
namespace TorusCount
open scoped BigOperators

private theorem card_indicator {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] :
    Fintype.card {x // p x} = ∑ x, if p x then 1 else 0 := by
  classical
  calc
    _ = (Finset.univ.filter p).card := Fintype.card_of_subtype _ (by simp)
    _ = _ := by simp

private theorem linear_count {K : Type} [Field K] [Fintype K] [DecidableEq K] (a b : K) :
    Fintype.card {y : K // a*y+b=0} + (if a=0 then 1 else 0) =
      1 + Fintype.card K * (if a=0 ∧ b=0 then 1 else 0) := by
  rw [card_indicator]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0 <;> simp [hb, Nat.add_comm]
  · have he (y : K) : a*y+b=0 ↔ y=(-b)/a := by
      rw [eq_div_iff ha]
      constructor <;> intro h <;> linear_combination h
    simp [he, ha]

theorem hypersurface_count {X K : Type} [Fintype X] [Field K] [Fintype K] [DecidableEq K]
    (F G : X → K) :
    Fintype.card {p : X × K // F p.1 * p.2 + G p.1 = 0} +
      Fintype.card {x : X // F x = 0} =
    Fintype.card X + Fintype.card K * Fintype.card {x : X // F x = 0 ∧ G x = 0} := by
  classical
  let e : {p : X × K // F p.1 * p.2 + G p.1 = 0} ≃
      (Σ x : X, {y : K // F x * y + G x = 0}) :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p => ⟨(p.1,p.2.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, card_indicator (fun x => F x = 0),
    card_indicator (fun x => F x = 0 ∧ G x = 0), Finset.mul_sum]
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    using Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => linear_count (F x) (G x))

theorem torus_card {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]
    [DecidableEq K] :
    Fintype.card {p : (ι → K) × K // (∏ i, p.1 i) * p.2 - 1 = 0} =
      (Fintype.card K - 1) ^ Fintype.card ι := by
  classical
  let e : {p : (ι → K) × K // (∏ i, p.1 i) * p.2 - 1 = 0} ≃ (ι → Kˣ) :=
    { toFun := fun p i => Units.mk0 (p.1.1 i) (by
        intro hi
        have hp := sub_eq_zero.mp p.2
        have hz : (∏ j, p.1.1 j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
        simp [hz] at hp)
      invFun := fun u => ⟨(fun i => (u i : K), (∏ i, (u i : K))⁻¹), by
        have hn : (∏ i, (u i : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
        simp [hn]⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change (∏ i, p.1.1 i)⁻¹ = p.1.2
          have hp := sub_eq_zero.mp p.2
          have hn : (∏ i, p.1.1 i) ≠ 0 := by intro h; simp [h] at hp
          apply mul_left_cancel₀ hn
          simpa [hn] using hp.symm
      right_inv := fun _ => by ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_units]

theorem obstruction {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]
    [DecidableEq K] (G : ((ι → K) × K) → K) :
    Fintype.card {p : ((ι → K) × K) × K //
      ((∏ i, p.1.1 i) * p.1.2 - 1) * p.2 + G p.1 = 0} ≠
    Fintype.card ((ι → K) × K) := by
  intro he
  let F : ((ι → K) × K) → K := fun x => (∏ i, x.1 i) * x.2 - 1
  have h := hypersurface_count F G
  change Fintype.card {p : ((ι → K) × K) × K // F p.1 * p.2 + G p.1 = 0} = _ at he
  rw [he, Nat.add_left_cancel_iff] at h
  have ht := torus_card (ι := ι) (K := K)
  change Fintype.card {p // F p = 0} = _ at ht
  have hdv : Fintype.card K ∣ (Fintype.card K - 1) ^ Fintype.card ι :=
    ⟨_, ht.symm.trans h⟩
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (ne_of_gt hq)
  have hd : p ∣ Fintype.card K - 1 := hp.dvd_of_dvd_pow (hpq.trans hdv)
  have hn := Nat.dvd_sub hpq hd
  rw [show Fintype.card K - (Fintype.card K - 1) = 1 by omega] at hn
  exact hp.not_dvd_one hn

end TorusCount

#find _ → (Ideal.comap _ _).IsMaximal
#find (Ideal.comap _ _).IsMaximal
#check Algebra.FiniteType.of_surjective
#check Ideal.Quotient.field
#check MvPolynomial.coeffs
#check MvPolynomial.mem_range_map_iff_coeffs_subset
```

