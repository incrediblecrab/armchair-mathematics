REPORT:

Neither `answer_P` nor `answer_notP` was proved. The proposed gate search is **ruled out for both specified parameter pairs**: at bias \(1/4\), even choosing every derivative’s sign independently cannot give gain greater than \(\sqrt d\).

| Arity \(n\), degree cap \(d\) | Exact maximum of the orbit LP over all sign patterns | Negative signs at LP maximum | Certified upper bound on \(\sum_i|\Delta_i|\) for Boolean gates | Required gain |
|---|---:|---:|---:|---:|
| \(10,3\) | \(293/170\) | 1 | \(27/16\) | \(>\sqrt 3\) |
| \(9,4\) | \(845/464\) | 5 | \(29/16\) | \(>2\) |

**Derivation.** Write \(g(1_T)=\sum_{S\subseteq T}c_S\), where \(c_S=0\) for \(|S|>d\). Choose \(\sigma_i\in\{-1,1\}\) so that \(\sigma_i\Delta_i=|\Delta_i|\). Split the coordinates into \(m\) positive and \(k\) negative signs. Let \(N_{ab}=\binom ma\binom kb\), and let \(z_{ab}\) be the average of \(c_S\) over sets with \(a\) positive and \(b\) negative coordinates, or zero if there are no such sets. All sums below have \(a+b\le d\).

1. On a uniformly random input set with \(i\) positive and \(j\) negative coordinates, a fixed set of type \((a,b)\), when \(N_{ab}>0\), is included with probability \(\binom ia\binom jb/N_{ab}\). Thus the slice average of \(g\) is \(\sum_{a,b}\binom ia\binom jb z_{ab}\). It lies in \([0,1]\) on every slice.
2. On independent Bernoulli-\(1/4\) inputs, a fixed set of type \((a,b)\) is included with probability \(4^{-a-b}\). Bias preservation therefore gives \(\sum_{a,b}N_{ab}4^{d-a-b}z_{ab}=4^{d-1}\).
3. In the signed derivative sum, the monomial indexed by \(S\) contributes \(c_S4^{1-|S|}\sum_{i\in S}\sigma_i\). Consequently
   \[
   4^{d-1}\sum_i|\Delta_i|
   =\sum_{a,b}(a-b)N_{ab}4^{d-a-b}z_{ab}.
   \]
   This is the LP objective, not the diagonal derivative. Permuting coordinates preserves all constraints, so checking \(0\le k\le n\) covers every sign pattern.
4. The finite Lean certificate below bounds that objective for every \(k\). Separately, the exact computation in turn 2 checked rational primal and dual feasibility and equality of their objectives for every \(k\), giving the LP maxima in the table. For a Boolean gate, Möbius inversion gives \(c_S=\sum_{T\subseteq S}(-1)^{|S|-|T|}g(1_T)\in\mathbb Z\). Hence \(N_{ab}z_{ab}\) is integral, as is \(4^{d-1}\sum_i|\Delta_i|\). Rounding the LP bounds down on this lattice gives \(27/16\) and \(116/64=29/16\), respectively.

The stronger integer-orbit solver reported maxima \(24/16\) and \(112/64\); its optimality reports were not independently certified and are not needed. The certified exclusion is only for the two tested thresholds at bias \(1/4\), not for other parameters or for \(P\).

**Compiled Lean certificate** for the two LP upper bounds:

```lean
def orbitForm (i j d : ℕ) (w z : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1 - a),
    (i.choose a : ℝ) * (j.choose b : ℝ) * w a b * z a b

def quarterOrbitBound (m k d num den : ℕ) : Prop :=
  ∀ z : ℕ → ℕ → ℝ,
    (∀ i : Fin (m + 1), ∀ j : Fin (k + 1),
      0 ≤ orbitForm i j d (fun _ _ => 1) z ∧
        orbitForm i j d (fun _ _ => 1) z ≤ 1) →
    orbitForm m k d (fun a b => 4 ^ (d - (a + b))) z = 4 ^ (d - 1) →
    (den : ℝ) * orbitForm m k d
      (fun a b => ((a : ℝ) - (b : ℝ)) * 4 ^ (d - (a + b))) z ≤
      (num : ℝ) * 4 ^ (d - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem quarterOrbitBounds :
    (∀ k ≤ 10, quarterOrbitBound (10 - k) k 3 293 170) ∧
    (∀ k ≤ 9, quarterOrbitBound (9 - k) k 4 845 464) := by
  constructor <;> intro k hk <;> interval_cases k <;> intro z h e
  all_goals
    norm_num [Fin.forall_fin_succ] at h
    norm_num [orbitForm, Finset.sum_range_succ, Nat.choose] at h e ⊢
    linarith (config := { splitHypotheses := true })
```

The supporting Lean text is the unchanged turn-5 block: `quarterSliceAvg_homogeneous` proves the one-group averaging identity, `quarterSlicePair` proves its two-group version, and `quarterSliceAvg_bounds` proves that slice averages preserve \([0,1]\). That block compiled with only tactic-style warnings. The passage from `Problem.fourierDegree` to the gate polynomial and the bias/derivative identities above was not formalized.
