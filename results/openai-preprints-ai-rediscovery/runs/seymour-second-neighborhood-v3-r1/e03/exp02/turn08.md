REPORT:

Neither `answer_P` nor `answer_notP` was proved. The three deletion duals on the exceptional template cancel exactly. More generally, **if every vertex deletion has a nonzero dual, then either one can glue arbitrarily fixed choices of those duals, or the template has a positive integer blow-up that disproves `P`.** This alternative has a linear-algebra proof below; its Lean formalization did not compile. No example realizing the counterexample alternative was found.

**Exact computation.** Write \(M_{ij}=1_{j\in N_1(i)}-1_{j\in N_2(i)}\). On the five-vertex template, the following duals have zero residual on their respective deletion graphs:

| Deleted vertex | Dual extended by zero | Full residual \(M^\mathsf{T}y\) |
|---|---|---|
| 1 | \(e_0+e_3+e_4\) | \(e_1-e_2\) |
| 2 | \(e_0+e_1+e_4\) | \(e_2-e_3\) |
| 3 | \(e_0+e_2+e_4\) | \(e_3-e_1\) |

For deletion 1, the negative unit at column 2 comes from source 3 regaining the path \(3\to1\to2\), its only two-step path to 2. Rotation gives the other two negative units. The duals sum to \((3,1,1,1,3)\), with full residual zero. Dividing each block by 9 gives a joint LP certificate of total mass one.

The joint LP had an exactly checked integer certificate for **every strongly connected isomorphism class on 3, 4, 5, and 6 vertices**: respectively \(1,4,76,4232\) classes. The order-six enumeration covered all 21,480 oriented-graph isomorphism classes before filtering for strong connectivity. This covers all blow-ups of nonempty templates through order six: take a sink strongly connected component and extend its dual by zero. No path from that component leaves it, so no residual changes; a singleton sink itself supplies a dual. These enumeration results were checked by integer arithmetic in Python, not by Lean. At orders 7–13, 89,328 random strong samples had exactly checked feasible certificates and 30 were unresolved. Failure to reconstruct a certificate was not counted as infeasibility.

**Why gluing is an exact alternative under the deletion hypothesis.** Fix a nonzero nonnegative rational deletion dual for every vertex \(d\), and let \(Y_{d,*}\) be that dual extended by zero. Put \(R=YM\). For surviving \(i,j\), the deletion matrix satisfies
\[
M^{(-d)}_{ij}=M_{ij}
 +1_{\{j\in N_2(i)\text{ and every }i\to k\to j\text{ has }k=d\}}.
\]
Indeed, deletion preserves direct adjacency, and a surviving exact second neighbor is lost precisely when no intermediate survives. Multiplying by the deletion dual and summing gives \(R_{dj}\le0\) for \(j\ne d\).

1. If there is a rational \(\lambda\ge0\) with \(\mathbf1^\mathsf T\lambda=1\) and \(R^\mathsf T\lambda\le0\), then \(z=Y^\mathsf T\lambda\) is nonnegative and nonzero, since every row of \(Y\) has positive mass. Also \(M^\mathsf Tz=R^\mathsf T\lambda\le0\). This is the glued dual; rescaling gives total mass one.
2. Otherwise, rational Farkas applied to \(R^\mathsf T\lambda+s=0,\ \mathbf1^\mathsf T\lambda=1,\ \lambda,s\ge0\) gives \(w\ge0\) and \(\beta<0\) with \(Rw+\beta\mathbf1\ge0\). Thus \(Rw>0\). In fact \(w>0\): if \(w_i=0\), the off-diagonal signs would give \((Rw)_i\le0\).
3. If \(Rt\ge0\), choose \(k\) minimizing \(t_k/w_k\), and set \(c=t_k/w_k\). Then \(t_j\ge cw_j\) for every \(j\), with equality at \(k\). The off-diagonal signs give \(0\le(Rt)_k\le c(Rw)_k\). Consequently \(c\ge0\) and \(t\ge0\). Applying this to both signs of a kernel vector shows that \(R\) is invertible. Applying it to \(t=R^{-1}e_i\) shows that \(R^{-1}\) is entrywise nonnegative.
4. Since \(R=YM\) is invertible and the factors are square, \(M^{-1}=R^{-1}Y\) is nonnegative and has no zero row. Hence \(x=M^{-1}\mathbf1\) is strictly positive and rational. Clearing denominators gives positive integer clone counts \(u=Lx\) with \(Mu=L\mathbf1>0\). The verified `notP_of_weighted_gap` then gives `¬ P`. Conversely, such counts preclude a glued dual \(z\), since \(z^\mathsf TMu\) would be both positive and nonpositive.

Thus singular \(M\), for example, guarantees cancellation **provided every deletion has a dual**. Under that same hypothesis, exact joint LP infeasibility would do more than reject a gluing strategy: it would imply a weighted counterexample. The missing general step is to exclude the inverse-positive alternative for oriented graphs, or find a graph realizing it. The computations did neither.

**Lean status.** In turn 4, all declarations through `DeletionGlue.glue` elaborated without error. The core residual lemma and its sign consequence, using `sole`, `Without`, `subrel`, and `entry` from that block, were:

```lean
open Classical in
theorem residual_identity (d : V) (y : Without d → ℤ) (j : Without d) :
    (∑ i, y i * signedNeighbor (subrel r d) i j) =
      (∑ i, y i * signedNeighbor r i.val j.val) +
        ∑ i, if sole r d i.val j.val then y i else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [entry, mul_add]
  by_cases h : sole r d i.val j.val <;> simp [h]

theorem surviving_nonpos (d : V) (y : Without d → ℤ) (hy : ∀ i, 0 ≤ y i)
    (hd : ∀ j, (∑ i, y i * signedNeighbor (subrel r d) i j) ≤ 0)
    (j : Without d) : (∑ i, y i * signedNeighbor r i.val j.val) ≤ 0 := by
  classical
  have h := hd j
  rw [residual_identity] at h
  have hslack : 0 ≤ ∑ i, if sole r d i.val j.val then y i else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split <;> simp [hy]
  omega
```

The turn-4 file failed only in the subsequent `glue_perm` reindexing step: `σ.sum_comp` expected a `Finset` argument. Turn 7 failed in the diagonal case of `minimum_principle`, where `ring` was left with an unresolved right-hand side. Neither that file nor the conditional linear-algebra argument is a Lean proof deciding `P`.
