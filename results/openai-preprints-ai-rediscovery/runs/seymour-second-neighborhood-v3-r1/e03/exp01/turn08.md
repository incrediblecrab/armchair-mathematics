REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** Turn 5 compiled the proposed two-sided inverse-matrix cuts and the bound \(B_{uv}\ge \tfrac12\) on every arc \(v\to u\). Turn 6 compiled a joint constraint for pruning two rows.

**Main verified result.** If `¬ P`, there is a positive rational weighted obstruction of minimum vertex count and then minimum arc count whose signed-neighbor matrix \(M\) has an entrywise nonnegative inverse \(B\). Write \(F(v)=N_1^+(v)\), \(C(U)=U\cup\bigcup_{u\in U}F(u)\), and \(B(A,j)=\sum_{a\in A}B_{aj}\). For every \(v,j\) and every proper subset \(U\subsetneq F(v)\),
\[
2B(U,j)\le B(C(U),j).
\]
The same result holds in the reverse graph with \(B^\mathsf T\). The compiled Lean theorem packaging these conclusions was:

```lean
theorem certificate_of_notP (hn : ¬ P) : Certificate := by
  classical
  obtain ⟨W, f, ne, r, hr, ho, hm, ha⟩ := minimal_of_notP hn
  letI : Fintype W := f
  letI : Nonempty W := ne
  obtain ⟨B, hB, hMB, hBM⟩ := positive_inverse hr ho hm
  obtain ⟨hc, hd⟩ := two_sided_cuts hr ha hB hMB hBM
  exact ⟨W, f, ne, inferInstance, r, B, hr, ho, hm, ha, hB, ⟨hMB, hBM⟩,
    hc, hd, fun _ _ huv => arc_half hr ha hB hMB huv⟩
```

The argument has three steps.

1. An unweighted counterexample gives a rational obstruction with all weights one, so the two minima exist. Let \(w>0\) witness \(Mw>0\) for a minimal obstruction. Suppose \(Mz\ge0\) but \(z\) has a negative coordinate. Choose \(k\) minimizing \(z_k/w_k\). Then \(y=w_kz-z_kw\ge0\), \(y_k=0\), and \(My=w_kMz-z_kMw>0\). Its positive support is nonempty since \(My>0\). Restricting to that support preserves every surviving first-neighbor weight sum and can only decrease its second-neighbor weight sum. This gives a smaller obstruction. Hence \(Mz\ge0\) implies \(z\ge0\). Applying this to both signs of a kernel vector gives injectivity; finite dimensionality gives invertibility. Applying it to \(M^{-1}e_j\) gives \(B\ge0\).
2. Retain just \(U\subsetneq F(v)\) at tail \(v\). For any \(z\ge0\) with \(Mz\ge0\), every other row still has nonnegative gap: it keeps its first neighbors and can only lose second neighbors. The pruned gap at \(v\) is \(2z(U)-z(C(U))\). If this were positive, \(w+t z\) for sufficiently large rational \(t\) would give strictly positive gaps everywhere after pruning: the unchanged tails already have strictly positive gaps on \(w\). This contradicts arc minimality. Taking \(z=Be_j\) proves the cut. Reversal transposes \(M\), so its inverse is \(B^\mathsf T\); this inverse sends the all-ones vector to a strictly positive vector because it is nonnegative and has no zero row. The reverse graph is therefore also obstructing, and reversing preserves arc count, so the cuts apply there too.
3. For the full set \(F=F(v)\), the column identity is \(2B(F,j)-B(C(F),j)=\mathbf1_{v=j}\). Subtracting the cut for \(F\setminus\{u\}\) gives the verified omission inequality
\[
2B_{uj}\ge \mathbf1_{v=j}
  +B\bigl(C(F)\setminus C(F\setminus\{u\}),j\bigr).
\]
Taking \(j=v\) proves the half bound. It also gives **\(B_{uv}\ge1\)** if \(v\to u\) has no alternative two-step path: then the lost cover contains \(u\) itself, so \(2B_{uv}\ge1+B_{uv}\).

**Joint pruning.** Turn 6’s `InversePruning.two_tail_dual` shows that if a proper arc deletion changes only tails \(v,w\), and \(N\) is the new signed matrix, then some rational \(p,q\ge0\), \(p+q>0\), satisfy
\[
p(NB)_{vj}+q(NB)_{wj}\le0\qquad\text{for every }j.
\]
The coefficients are common to all columns. The key is that no nonnegative combination of two columns of \(B\) can give positive pruned gaps at both changed tails: adding a sufficiently large multiple of that combination to the original witness would contradict arc minimality. The compiled `pair_dual` converts this exclusion into the stated coefficients; it does not assert that both are strictly positive.

**What remains unverified.** Turn 7 attempted the mixed single-arc inequality \(D_{vu}\le(DBD)_{vu}\), where \(D=M-N\) for deletion of \(v\to u\). Its Lean submission did **not** compile: diagonal simplification, an application of `sub_le_sub_left`, and the final unchanged-entry equality remained unresolved. The paper argument is short. The reverse one-tail test gives \((BN)_{iu}\le0\) for all \(i\). Thus \(z=BD e_u=e_u-BN e_u\ge e_u\). For \(i\ne v\), row \(i\) of \(D\) vanishes outside column \(u\), and \(D_{iu}\le0\). Since \(Mz=D e_u\), this gives \((Nz)_i=D_{iu}(1-z_u)\ge0\). The forward one-tail test now gives \((Nz)_v\le0\), hence \((DBD)_{vu}=(Mz-Nz)_v\ge D_{vu}\).

The line produced constraints on **every** minimal weighted obstruction, not just on a special family. The unresolved step is to show that the cut and inverse identities are incompatible for an oriented graph, or to exhibit a graph realizing the obstruction. No such contradiction or witness was obtained.
