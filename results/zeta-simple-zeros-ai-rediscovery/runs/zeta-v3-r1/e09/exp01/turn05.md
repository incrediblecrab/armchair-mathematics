```lean
namespace GramSkew

/-- Difference of the indicators of residues 1 and 0, respectively. -/
def score (k : ℕ) : ℤ := if k % 3 = 1 then 1 else if k % 3 = 0 then -1 else 0

def wastedTriples (k : ℕ) : ℕ := k / 3 - (if k % 3 = 1 then 1 else 0)

theorem score_phase_difference (k : ℕ) :
    3 * score k = (if k % 3 = 1 then (2 : ℤ) else -1) -
      (if (k+1) % 3 = 1 then (2 : ℤ) else -1) := by
  unfold score
  split_ifs <;> omega

theorem bin_identity (k : ℕ) :
    (k : ℤ) + 3 * (if k = 1 then (1 : ℤ) else 0) =
      2 + 2 * score k + 3 * (wastedTriples k : ℤ) := by
  have hd := Nat.mod_add_div k 3
  have hr := Nat.mod_lt k (by decide : 0 < 3)
  unfold score wastedTriples
  split_ifs <;> omega

theorem certified_skew_bound {T : ℝ} {M : ℕ}
    (hN : 0 < zeroCount T) (D : Fin M → Set ℂ) (Z : Fin M → Multiset ℂ)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hreflect : ∀ i, ∀ ρ ∈ Z i, 1 - (starRingEnd ℂ) ρ ∈ Z i)
    (hlisted : ∀ i, ∀ ρ ∈ Z i, ρ ∈ D i ∧ ρ ∈ nontrivialZerosUpTo T ∧
      analyticOrderAt riemannZeta ρ = (Z i).count ρ)
    (hbudget : (∑ j, (Z j).card) ≤ zeroCount T) :
    2 * (M : ℤ) + 2 * (∑ j, score (Z j).card) ≤
      (zeroCount T : ℤ) + 3 * (simpleCriticalZeroCount T : ℤ) := by
  classical
  let U := Finset.univ.filter (fun j => (Z j).card = 1)
  let e : Fin U.card ≃ ↥U := (Fintype.equivFinOfCardEq (by simp)).symm
  let f (i : Fin U.card) : Fin M := (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hone (i : Fin U.card) : (Z (f i)).card = 1 :=
    (Finset.mem_filter.mp (e i).property).2
  have hs : U.card ≤ simpleCriticalZeroCount T :=
    certified_family_le_simpleCriticalZeroCount hN (fun i => D (f i)) (fun i => Z (f i))
      (by intro i j hij; exact hdisj (fun heq => hij (hf heq)))
      hone (fun i => hreflect (f i)) (fun i => hlisted (f i))
  have hsingle :
      (∑ j, if (Z j).card = 1 then (1 : ℤ) else 0) = (U.card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [U]
  have hbin (j : Fin M) :
      2 + 2 * score (Z j).card ≤
        ((Z j).card : ℤ) + 3 * (if (Z j).card = 1 then (1 : ℤ) else 0) := by
    rw [bin_identity]
    have hw : 0 ≤ (wastedTriples (Z j).card : ℤ) := by positivity
    omega
  have ht :
      2 * (M : ℤ) + 2 * (∑ j, score (Z j).card) ≤
        (∑ j, ((Z j).card : ℤ)) + 3 * (U.card : ℤ) := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (M : ℤ) 2, hsingle] using
      (Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin M) _ => hbin j))
  have hb : (∑ j, ((Z j).card : ℤ)) ≤ (zeroCount T : ℤ) := by exact_mod_cast hbudget
  have hs' : (U.card : ℤ) ≤ (simpleCriticalZeroCount T : ℤ) := by exact_mod_cast hs
  linarith only [ht, hb, hs']

theorem density_of_skew_mean (M : ℝ → ℕ) (Q : ℝ → ℤ) (c : ℝ)
    (hmesh : ∀ᶠ T in Filter.atTop, 0 < zeroCount T →
      2 * (M T : ℤ) + 2 * Q T ≤ (zeroCount T : ℤ) + 3 * (simpleCriticalZeroCount T : ℤ))
    (hM : ∀ η > 0, ∀ᶠ T in Filter.atTop, (1 - η) * (zeroCount T : ℝ) ≤ M T)
    (hQ : ∀ η > 0, ∀ᶠ T in Filter.atTop, (c - η) * (zeroCount T : ℝ) ≤ Q T) :
    SimpleCriticalLowerDensityAtLeast ((1 + 2*c)/3) := by
  intro ε hε
  filter_upwards [hmesh, hM (3*ε/4) (by positivity), hQ (3*ε/4) (by positivity)]
    with T hm hn hq
  by_cases hp : 0 < zeroCount T
  · have hb : 2 * (M T : ℝ) + 2 * (Q T : ℝ) ≤
        (zeroCount T : ℝ) + 3 * (simpleCriticalZeroCount T : ℝ) := by
      exact_mod_cast hm hp
    linarith only [hb, hn, hq]
  · have hz : zeroCount T = 0 := by omega
    simp [hz]

/-- Even exactly uniform endpoint residues are compatible with no singleton bins
and equality at the original one-quarter threshold. -/
theorem flat_marginal_example :
    ∃ B : List ℕ, B ≠ [] ∧ B.sum = B.length ∧ B.count 1 = 0 ∧
      4 * (B.filter (fun k => k % 3 == 1)).length = B.length ∧
      (let P := (List.range B.length).map (fun j => (((B.take j).sum : ℤ) - (j : ℤ)) % 3)
       P.count 0 = P.count 1 ∧ P.count 1 = P.count 2) := by
  refine ⟨[4,0,0,0, 0,4,0,0, 0,0,4,0], ?_⟩
  decide

end GramSkew
```
