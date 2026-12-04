```lean
namespace GramMesh

theorem certified_residue_count {T : ℝ} {M : ℕ}
    (hN : 0 < zeroCount T) (D : Fin M → Set ℂ) (Z : Fin M → Multiset ℂ)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hreflect : ∀ i, ∀ ρ ∈ Z i, 1 - (starRingEnd ℂ) ρ ∈ Z i)
    (hlisted : ∀ i, ∀ ρ ∈ Z i, ρ ∈ D i ∧ ρ ∈ nontrivialZerosUpTo T ∧
      analyticOrderAt riemannZeta ρ = (Z i).count ρ)
    (hbudget : (∑ j, (Z j).card) ≤ zeroCount T) :
    4 * (Finset.univ.filter (fun j => (Z j).card % 3 = 1)).card ≤
      zeroCount T + 3 * simpleCriticalZeroCount T := by
  classical
  let K (j : Fin M) := (Z j).card
  let U := Finset.univ.filter (fun j => K j = 1)
  let e : Fin U.card ≃ ↥U := (Fintype.equivFinOfCardEq (by simp)).symm
  let f (i : Fin U.card) : Fin M := (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hone (i : Fin U.card) : (Z (f i)).card = 1 :=
    (Finset.mem_filter.mp (e i).property).2
  have hs : U.card ≤ simpleCriticalZeroCount T :=
    certified_family_le_simpleCriticalZeroCount hN (fun i => D (f i)) (fun i => Z (f i))
      (by intro i j hij; exact hdisj (fun heq => hij (hf heq)))
      hone (fun i => hreflect (f i)) (fun i => hlisted (f i))
  have hbin (j : Fin M) :
      4 * (if K j % 3 = 1 then 1 else 0) ≤ K j + 3 * (if K j = 1 then 1 else 0) := by
    split_ifs <;> omega
  have hcard (p : Fin M → Prop) [DecidablePred p] :
      (∑ j, if p j then (1 : ℕ) else 0) = (Finset.univ.filter p).card := by
    rw [← Finset.sum_filter]
    simp
  have htotal :
      4 * (Finset.univ.filter (fun j => K j % 3 = 1)).card ≤
        (∑ j, K j) + 3 * U.card := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hcard, U] using
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hbin j))
  exact htotal.trans (Nat.add_le_add hbudget (Nat.mul_le_mul_left 3 hs))

theorem density_of_residue_surplus (A : ℝ → ℕ) (q : ℝ)
    (hmesh : ∀ᶠ T in Filter.atTop, 0 < zeroCount T →
      4 * A T ≤ zeroCount T + 3 * simpleCriticalZeroCount T)
    (hres : ∀ η > 0, ∀ᶠ T in Filter.atTop, (q - η) * (zeroCount T : ℝ) ≤ A T) :
    SimpleCriticalLowerDensityAtLeast ((4*q - 1)/3) := by
  intro ε hε
  filter_upwards [hmesh, hres (3*ε/4) (by positivity)] with T hm hr
  by_cases hn : 0 < zeroCount T
  · have hb : 4 * (A T : ℝ) ≤ (zeroCount T : ℝ) + 3 * (simpleCriticalZeroCount T : ℝ) := by
      exact_mod_cast hm hn
    linarith only [hb, hr]
  · have hz : zeroCount T = 0 := by omega
    simp [hz]

end GramMesh
```
