REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The original five-bit substitution is optimal among all full-rank parity substitutions of this seed, at every degree cap:** its cascade score is \(23/10\), and the maximum of the score divided by \(D\sqrt n\) is \(23/(20\sqrt5)\). This is an optimum for the specified cascade score, not an upper bound on the influence of every individual cascade realization.

**Reduction and exact search.** Quotienting by global reversal gives 16 seed inputs, six with nonzero value. The occupied nonconstant Walsh masks are \(1,2,3,4,5,6,8,9,10,12\). Write \(r_v=20w(v)\). The complete nonzero-direction table is:

| Directions \(v\), in decimal | \(16e_v\) | \(16o_v\) | \(r_v\) |
|---|---:|---:|---:|
| 1, 2, 3 | 4 | 0 | 8 |
| 4, 8, 15 | 6 | 0 | 10 |
| 7, 11, 12 | 2 | 2 | 10 |
| 5, 6, 9, 10, 13, 14 | 4 | 2 | 12 |

`puWalshCertificate` and `puRewardCertificate` compiled in turn 5: they check the Walsh expansion and the reward identity against the seed itself. For full-rank columns, the quotient input is uniform and distinct Walsh masks remain distinct after substitution. Thus the degree is exactly the maximum row load \(L_a=\sum_{a\cdot v=1}m_v\). Put \(Q=\sum_v r_vm_v\), so the score is \(Q/20\). Zero columns can be discarded: they change neither score nor degree.

The exact enumeration visited columns in nondecreasing order, pruning only when adding a column would exceed a row cap, and scored every multiset whose XOR span had size 16. The results are:

| Cap \(D\) | \(n\) | Full-rank multisets | Best score | Squared normalized score at that cap |
|---:|---:|---:|---:|---:|
| 2 | 4 | 5 | \(19/10\) | \(361/1600\) |
| 2 | 5 | 1 | \(23/10\) | \(529/2000\) |
| 3 | 4 | 280 | \(23/10\) | \(529/3600\) |
| 3 | 5 | 141 | \(13/5\) | \(169/1125\) |
| 3 | 6 | 15 | \(29/10\) | \(841/5400\) |

The original columns are \((1,2,4,8,15)\). Adding column \(5\) gives the best degree-three score: the raw score increases, but the normalized score falls.

**Why higher caps cannot improve the ratio.** Identify the ten occupied masks with the edges of \(K_5\): a column is a cut, and a row is loaded exactly when its edge crosses the cut. Price the seven edges incident to vertex 0 or 1 at 2 each, and the remaining three at 3 each. Each column's crossing-edge price covers its reward, as checked on the 15 directions. Summing by rows gives \(Q\le23D\); summing the maximum reward per column gives \(Q\le12n\). Hence for \(D\ge3\),
\[
\frac{(Q/20)^2}{D^2n}\le\frac{276}{400D}<\frac{529}{2000}.
\]

For \(D\le2\), full rank gives \(n\ge4\), and each column crosses at least four edges, so \(4n\le10D\). This forces \(D=2\) and \(n\in\{4,5\}\). In fact every column must be a singleton cut up to complement. To see this, suppose a used cut \(v\) has sides of size two and three, and let \(k\) join the two vertices on its smaller side. Every nonzero cut \(w\) shares at least \(2+4\mathbf1_{w=v}+\mathbf1_{w\text{ crosses }k}\) crossing edges with \(v\), by the finite check `ptCutCertificate`. Summing over columns gives at least \(2n+4m_v+L_k\ge13\), since full rank implies \(L_k\ge1\). But the six edges crossing \(v\) each have load at most two, giving at most 12. Thus at \(n=4\), \(Q\le10n=40\), too small to tie the original. At \(n=5\), the price bound gives \(Q\le46\), attained by the original.

The compiled Lean text for the all-cap certificate is in turn 4 (`ptDual`, `ptDegreeTwoRigidity`, `ptFiveOptimal`, `ptOriginalAttains`). In particular, the exact result and attainment check were:

```lean
theorem ptFiveOptimal (m : Fin 16 → ℕ) (D : ℕ) (hm : m 0 = 0)
    (hn : 4 ≤ ∑ v, m v)
    (hsep : ∀ j, 1 ≤ ∑ v, ptHit j v * m v)
    (hcap : ∀ j, (∑ v, ptHit j v * m v) ≤ D) :
    5 * (∑ v, ptReward v * m v)^2 ≤ 529 * D^2 * ∑ v, m v := by
  have hc : ∀ v, ptReward v ≤ ∑ j, ptPrice j * ptHit j v := by decide
  have hp : (∑ j, ptPrice j) = 23 := by decide
  have h₁ := ptDual m ptReward ptPrice D hc hcap
  rw [hp] at h₁
  by_cases hD : 3 ≤ D
  · have hr : ∀ v, ptReward v ≤ 12 := by decide
    have h₂ : (∑ v, ptReward v * m v) ≤ 12 * ∑ v, m v := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hr v)
    have hh := Nat.mul_le_mul h₁ h₂
    have hd : 1380 ≤ 529 * D := by omega
    have he := Nat.mul_le_mul_right (D * ∑ v, m v) hd
    nlinarith only [hh, he]
  · have hc4 : ∀ v : Fin 16, (if v = 0 then 0 else 4) ≤
          ∑ j : Fin 10, 1 * ptHit j v := by decide
    have h₄ := ptDual m (fun v => if v = 0 then 0 else 4) (fun _ => 1) D hc4 hcap
    have he : (∑ v : Fin 16, (if v = 0 then 0 else 4) * m v) =
        4 * ∑ v, m v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = 0 <;> simp [hv, hm]
    have hten : (∑ _j : Fin 10, (1 : ℕ)) = 10 := by decide
    rw [he, hten] at h₄
    have hd : D = 2 := by omega
    subst D
    by_cases hn5 : 5 ≤ ∑ v, m v
    · nlinarith only [Nat.mul_le_mul h₁ h₁, hn5]
    · have hsize : (∑ v, m v) = 4 := by omega
      have hr : ∀ v, (∑ j, ptHit j v) = 4 → ptReward v ≤ 10 := by decide
      have h₂ : (∑ v, ptReward v * m v) ≤ 10 * ∑ v, m v := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : m v = 0
        · simp [hv]
        · exact Nat.mul_le_mul_right _ (hr v (ptDegreeTwoRigidity m hm hn hsep hcap v hv))
      rw [hsize] at h₂ ⊢
      nlinarith only [Nat.mul_le_mul h₂ h₂]

def ptOriginal : Fin 16 → ℕ := ![0,1,1,0,1,0,0,0,1,0,0,0,0,0,0,1]

theorem ptOriginalAttains :
    (∀ j, (∑ v, ptHit j v * ptOriginal v) = 2) ∧
    (∑ v, ptOriginal v) = 5 ∧ (∑ v, ptReward v * ptOriginal v) = 46 ∧
    5 * (∑ v, ptReward v * ptOriginal v)^2 =
      529 * 2^2 * ∑ v, ptOriginal v := by decide
```

**Exact raw optimum for every cap.** Turn 7 also compiled `pvParityOpt`, `pvCopiesSpec`, and `pvTailsAttain`. Let \(t\) be the XOR of all columns, and let \(\ell_t\) be the sum of singleton rewards on the smaller side of cut \(t\). Each edge load has parity equal to whether the edge crosses \(t\). At cap \(2k+1\), this gives \(L_j\le2k+\mathbf1_{j\text{ crosses }t}\); at cap \(2k\), it gives \(L_j+\mathbf1_{j\text{ crosses }t}\le2k\). `pvPricesValid` certifies total-price-23 covers with crossing price respectively \(r_t\) and \(\ell_t\). Summing the row inequalities gives
\[
Q\le46k+r_t\quad(D=2k+1),\qquad Q\le46k-\ell_t\quad(D=2k).
\]
For \(k\ge1\), the unrestricted-tag full-rank maxima are therefore **\(46k+12\)** and **\(46k\)**, respectively: take \(k\) copies of the original five columns and, for the odd cap, add one reward-12 column. More precisely, every odd-cap tag bound is attained by adding \(t\) if nonzero. Every even-cap tag bound is attained by deleting one singleton for each vertex on the smaller side of \(t\); this retains full rank for \(k\ge2\).

**Limitation.** The fixed-seed counterexample route is exhausted for this objective. More generally, if the occupied Walsh masks have span rank \(s\), choose a basis of \(s\) occupied masks. Every effective nonzero column hits at least one basis row, so \(n\le sD\). Since \(w(v)\le1\), the normalized score is at most \(\sqrt n/D\le\sqrt{s/D}\). Thus a divergent family from this method requires **unbounded \(s/D\)**, not merely larger column multiplicities. No such family, or uniform bound for growing seeds, was established.
