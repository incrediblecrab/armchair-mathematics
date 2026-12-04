REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The disjoint-cycle batch identity is proved in Lean. The common-inverse inequalities for all batches are not jointly contradictory:** a seven-vertex integral matrix relaxation satisfies them all, with explicit certificates. It is not a graph counterexample. In fact, a proper restriction of that relaxation is already strict.

**Batch identity.** Let \(s\) be the cyclic successor, \(h_i=1[i\in H]\), and \(c_i=1+1[v_i\in N_2^+(u_i)]\). Under the stated singleton \(K_i,L_i\) and disjoint-endpoint hypotheses, the entire update is
\[
N_H=M+\sum_i c_i h_i\,e_{u_i}e_{v_i}^{\mathsf T}
       -\sum_i\max(h_i,h_{s(i)})\,e_{u_i}e_{v_{s(i)}}^{\mathsf T}.
\]
A new two-step path cannot use two inserted arcs, since no head is a tail. If only its first arc is new, the \(K_i\) hypothesis identifies its only previously unreached target. If only its second arc is new, the \(L_i\) hypothesis identifies its only previously unreaching source. These give the **same** loss cell for adjacent insertions. Thus a full cycle of length \(m\) pays exactly \(m\) losses, not \(2m\).

Write the update as \(N_H=M+UA_HQ^{\mathsf T}\), where \(U,Q\) select tails and heads. Suppose \(MB=I\), \(B\ge0\), and \(0\ne y\ge0\) satisfies \(y^{\mathsf T}N_H\le0\). With \(z^{\mathsf T}=y^{\mathsf T}U\), right multiplication first by \(B\), then by \(U\), gives
\[
y^{\mathsf T}+z^{\mathsf T}A_HQ^{\mathsf T}B\le0,\qquad
z^{\mathsf T}(I+A_HQ^{\mathsf T}BU)\le0.
\]
Here \(z\ge0\) and \(z\ne0\): otherwise the first inequality forces \(y=0\). All batches therefore use the same matrix \(Q^{\mathsf T}BU\).

There is also a limitation on **common** weights. If the same weights witness strictness before insertion and after a nonempty proper batch, choose the first selected index \(j\) in a run. Inserting just \(j\) leaves its row and its predecessor’s row exactly as in the batch; every other row is as in the base. Thus the same weights already work for a singleton. This does not apply to a full cycle or to a refit that is not strict for the base.

**An exact obstruction to the matrix-only argument.** On vertices \(0,\ldots,6\), take the genuine first-neighbor rows
\[
(\{1\},\{2,6\},\{0\},\{2,4\},\{2,5\},\{0,1,3\},\{3\}).
\]
The three pairs have tails \((0,1,2)\), heads \((3,4,5)\), and gains \((1,1,1)\). Form \(A\) from the genuine signed matrix by changing four second-neighbor entries from \(-1\) to \(0\):
\[
(0,6),\quad(1,3),\quad(4,0),\quad(6,4).
\]
None is a gain or loss cell. The determinant is \(1\), and the rows of \(B=A^{-1}\) are
```
2 1 2 1 1 1 0
2 1 1 1 1 1 0
1 1 1 1 1 1 0
1 1 1 1 1 1 1
3 1 2 2 2 1 1
2 1 1 1 2 1 1
1 1 1 0 0 0 0
```
In particular \(B\mathbf1=(8,7,6,7,12,9,3)^{\mathsf T}>0\) witnesses base strictness.

All seven nonempty batches are blocked, even on both sides. For a short certificate, put \(y=e_0+e_2+e_3\), \(x=e_1+e_4+e_5\), and \(d_{ij}=\max(h_i,h_j)\). Direct multiplication gives \(y^{\mathsf T}A=e_4^{\mathsf T}-e_5^{\mathsf T}\) and \(Ax=e_0-e_2\). Consequently the relaxed batch matrix satisfies
\[
\begin{aligned}
y^{\mathsf T}N_H
 &= (h_0-d_{20})e_3^{\mathsf T}+(1-d_{01})e_4^{\mathsf T}+(h_2-1)e_5^{\mathsf T},\\
N_Hx
 &= (1-d_{01})e_0+(h_1-d_{12})e_1+(h_2-1)e_2 .
\end{aligned}
\]
Both are nonpositive whenever \(h_0\lor h_1\). The only remaining nonempty batch is \(\{2\}\); there \(\mathbf1^{\mathsf T}N_H=0=N_H\mathbf1\). Hence multiplication by the **same** nonnegative \(B\) preserves the certificate inequalities for every batch. A left certificate excludes every positive refit \(w\): \(N_Hw>0\) would give \(0<y^{\mathsf T}N_Hw\le0\).

The example fails minimum order for an explicit reason. Delete vertex \(5\), recompute distances, and retain an omission only if the corresponding second neighbor still exists. On the remaining vertices \((0,1,2,3,4,6)\), the weights \((3,2,1,2,3,3)\) give gap **exactly one in every row**. Also, the original four omissions are not permitted by `secondNeighbors`, so the strict base is not evidence for `answer_notP`.

**What proper restrictions add.** Turns 17–18 gave an exact computational exclusion for a continuous seven-vertex relaxation, not just a grid search. The model fixes the three marked disjoint pairs, keeps gain cells exact, and permits independent nonempty weakenings of old second entries from \(-1\) to \(-1+\alpha_{ab}\), \(0\le\alpha_{ab}\le1\). On restrictions, distances are recomputed before applying surviving weakenings. No such instance has all three properties: a base strict on both sides, every nonempty batch blocked on both sides, and every nonempty proper restriction of all eight variants blocked on both sides.

The checks establishing that limited result were:

1. The hypotheses force directed triangles on the tails and on the heads. Enumerating the remaining cross arcs and the incidences of the seventh vertex gave **10,496** valid marked instances modulo simultaneous rotation.
2. A positive weakening on a second cell of a proper induced directed cycle is impossible under the restriction tests. On that cycle the inequalities are \(w_{i+1}>(1-\alpha_i)w_{i+2}\). If some \(\alpha_i>0\), choose the weights strictly decreasing along the other comparisons and sufficiently close to \(1\) that the weakened comparison still holds. This supplies a strict proper restriction.
3. For each remaining support of weakenings, the all-ones parameter corner entrywise dominates the whole box. A dual on either side at that corner therefore excludes base strictness on both sides throughout the box. Exact checks left **85** candidate boxes.
4. For source \(M\) and target \(T\), the transfer certificate was a pair \(P,Q\ge0\) with no zero row of \(Q\) and \(TP\ge QM\). If \(w>0\) and \(Mw>0\), then \(TPw\ge QMw>0\). Although \(Pw\) may have zeros, adding a sufficiently small positive constant to all coordinates preserves strict gaps. A target was either a nonempty batch or a proper restriction; source and target could each be transposed. The inequalities were checked in integer arithmetic at corners. Since the matrices depend affinely on the parameters, one certificate works on the convex hull of its checked corners.
5. Turn 17 found 26 proper-restriction transfers and 25 batch transfers; 33 further boxes were contained in certified boxes. The one remaining six-parameter box had no single uniform transfer found. Turn 18 covered **all \(6!=720\) coordinate-order simplices** with 12 certificates. Each simplex is the convex hull of its seven ordered binary corners. This last step, not the earlier sampling of 641 rays, is what excludes intermediate parameter values.

The finite enumeration and its certificates were checked in Python, **not** formalized as a Lean enumeration theorem. The general transfer and convex-combination steps were proved in Lean.

**Lean record.** The exact compiled proof texts are the complete blocks in turns **3**, **11**, and **19**, respectively, each with exit status 0. The principal conclusions, quoted in their declaration contexts, are:

```lean
-- Turn 3: BatchInsertion.coeff_batch
include hK hL in
theorem coeff_batch [Fintype V] (hr : IsOriented r)
    (disj : ∀ i j, u i ≠ v j)
    (missing : ∀ i, ¬ r (u i) (v i)) (revMissing : ∀ i, ¬ r (v i) (u i))
    (a b : V) :
    signedNeighbor (augmented r u v H) a b = signedNeighbor r a b +
      (if added u v H a b then (if reached r a b then (2 : ℤ) else 1) else 0) -
      (if paid u v s H a b then 1 else 0) := by
  have ho := oriented u v H hr disj revMissing
  simp only [sign_formula ho, sign_formula hr, reached_batch u v s H hK hL disj]
  by_cases ha : added u v H a b
  · have hn : ¬ r a b := by
      obtain ⟨i, _, rfl, rfl⟩ := ha
      exact missing i
    have np : ¬ paid u v s H a b := by
      obtain ⟨i, _, rfl, rfl⟩ := ha
      rintro ⟨j, _, ej, fj⟩
      have ij := u.injective ej
      subst j
      exact hr.loopless (v i) (((hK i (v i)).mpr fj).1)
    by_cases old : reached r a b <;> simp [augmented, ha, hn, np, old] <;> ring
  · by_cases hp : paid u v s H a b
    · have no : ¬ reached r a b := by
        obtain ⟨i, _, rfl, rfl⟩ := hp
        exact ((hK i _).mpr rfl).2
      have hn : ¬ r a b := fun h => no (Or.inl h)
      simp [augmented, ha, hp, no, hn]
    · simp [augmented, ha, hp]
```

```lean
-- Turn 11: BatchRefit.projected_dual
theorem projected_dual [DecidableEq I]
    (M B : Matrix V V ℚ) (U Q : Matrix V I ℚ) (A : Matrix I I ℚ)
    (hMB : M * B = 1) (hB : ∀ i j, 0 ≤ B i j) (hU : ∀ i j, 0 ≤ U i j)
    (y : V → ℚ) (hy : ∀ i, 0 ≤ y i) (hpos : ∃ i, 0 < y i)
    (hd : ∀ j, (y ᵥ* (M + U * A * Q.transpose)) j ≤ 0) :
    let z := y ᵥ* U
    (∀ i, 0 ≤ z i) ∧ (∃ i, 0 < z i) ∧
    (∀ k, y k + ((z ᵥ* A) ᵥ* (Q.transpose * B)) k ≤ 0) ∧
    (∀ k, (z ᵥ* (1 + A * (Q.transpose * B * U))) k ≤ 0) := by
  let z := y ᵥ* U
  have hz (i : I) : 0 ≤ z i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hy j) (hU j i)
  have he : (y ᵥ* (M + U * A * Q.transpose)) ᵥ* B =
      y + (z ᵥ* A) ᵥ* (Q.transpose * B) := by
    rw [vecMul_vecMul, add_mul, hMB, vecMul_add, vecMul_one]
    simp only [z, vecMul_vecMul, Matrix.mul_assoc]
  have hfull (k : V) : (y + (z ᵥ* A) ᵥ* (Q.transpose * B)) k ≤ 0 := by
    rw [← he]
    exact left_nonpos _ B hd hB k
  refine ⟨hz, ?_, hfull, ?_⟩
  · by_contra! h
    have e : z = 0 := funext fun i => le_antisymm (h i) (hz i)
    obtain ⟨k, hk⟩ := hpos
    have hh := hfull k
    simp [e] at hh
    exact hk.not_ge hh
  · intro k
    have hh := left_nonpos _ U hfull hU k
    simpa only [add_vecMul, vecMul_vecMul, vecMul_add, vecMul_one, Matrix.mul_assoc, z]
      using hh
```

```lean
-- Turn 19: BatchTransfer.corner_transfer
theorem corner_transfer (μ : K → ℚ) (hμ : ∀ k, 0 ≤ μ k)
    (M : K → Matrix V V ℚ) (T : K → Matrix J J ℚ) (P Q : Matrix J V ℚ)
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hrow : ∀ i, ∃ j, 0 < Q i j)
    (hcorner : ∀ k i j, (Q * M k) i j ≤ (T k * P) i j)
    (w : V → ℚ) (hw : ∀ j, 0 < w j) (hg : ∀ j, 0 < (mix μ M *ᵥ w) j) :
    ∃ z : J → ℚ, (∀ i, 0 < z i) ∧ ∀ i, 0 < (mix μ T *ᵥ z) i := by
  classical
  apply strict_transfer (mix μ M) (mix μ T) P Q hP hQ hrow _ w hw hg
  intro i j
  calc
    (Q * mix μ M) i j = ∑ k, μ k * (Q * M k) i j := by
      change (∑ a, Q i a * ∑ k, μ k * M k a j) =
        ∑ k, μ k * ∑ a, Q i a * M k a j
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ k, μ k * (T k * P) i j :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcorner k i j) (hμ k)
    _ = (mix μ T * P) i j := by
      symm
      change (∑ a, (∑ k, μ k * T k i a) * P a j) =
        ∑ k, μ k * ∑ a, T k i a * P a j
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
```

The matrix-only route is ruled out by the explicit simultaneous certificates. Proper-restriction transfers remain viable, but there is no argument here that such a transfer exists at arbitrary order, or that every hypothetical extremum contains the required disjoint cycle.
