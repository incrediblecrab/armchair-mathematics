REPORT:

Neither `answer_P` nor `answer_notP` is proved. The insertion line did yield an **exact criterion for a common strict witness**, not just a necessary test. The graph update compiled in turn 3, and the rational inverse-matrix criterion and empty-\(L\) cut compiled in turn 5. The criterion excludes 18 six-vertex templates by strict cycles that the empty-\(K\), empty-\(L\) test alone misses.

**The insertion criterion.** Suppose a rational weighted obstruction exists. Choose one of minimum vertex order, then maximum arc count at that order. Write \(M\) for its signed-neighbor matrix. Vertex minimality alone gives \(B=M^{-1}\ge0\): if \(Mw>0,\ w>0,\ Mz\ge0\), and some \(z_i<0\), minimize \(z_k/w_k\). Then \(s=w_kz-z_kw\ge0,\ s_k=0,\ Ms>0\). Restricting to its nonempty positive support preserves first-neighbor weights and can only lose second-neighbor weights, giving a smaller obstruction. Thus \(Mz\ge0\Rightarrow z\ge0\). Applying this to both signs of a kernel vector proves invertibility, then applying it to the inverse columns proves \(B\ge0\). This argument does not assume arc-minimal pruning cuts.

Insert \(u\to v\) at a missing pair, and let \(N\) be the new matrix. Put \(R_i=F_i\cup S_i\), \(K=F_v\setminus R_u\), \(L=\{i:i\to u,\ v\notin R_i\}\), and \(c=1+\mathbf1[v\in S_u]\). Then
\[
N-M=(c e_u-\mathbf1_L)e_v^\top-e_u\mathbf1_K^\top.
\]
Indeed, the entry \((u,v)\) becomes \(+1\) from either \(0\) or \(-1\). New two-step paths using the inserted arc first contribute exactly the new seconds \(K\) of \(u\); those using it last contribute \(v\) as a new second exactly for tails in \(L\). There is no overlap: \(u\notin L\) and \(v\notin K\).

Write \(B(K,L)=\sum_{k\in K,l\in L}B_{kl}\), \(a=1-B(v,L)\), and \(t=c-B(K,L)\). Then
\[
\boxed{\quad
\exists x>0:\ Mx>0,\ Nx>0
\quad\Longleftrightarrow\quad
a>0\ \land\ \exists j:\ 
t B_{vj}+a\bigl(\mathbf1[j=u]-B(K,j)\bigr)>0 .
\quad}
\]
To see both directions, normalize \(x_v=1\). Away from \(u\), the two gap requirements together say \((Mx)_i>\mathbf1[i\in L]\). At \(u\), the old gap must also be positive and \(u\notin L\), so write \(Mx=\mathbf1_L+h\) with \(h>0\). Conversely, any such \(h\) gives \(x=B(\mathbf1_L+h)>0\), since every row of \(B\) is nonnegative and nonzero. The normalization is \(B_vh=a\). The only remaining requirement, \((Nx)_u>0\), is
\[
t+\sum_j d_jh_j>0,\qquad d_j=\mathbf1[j=u]-B(K,j).
\]
Necessarily \(a>0\), and \(\sum_j(tB_{vj}+ad_j)h_j=a(t+\sum_jd_jh_j)>0\), so some coefficient is positive. Conversely, if one coefficient is positive, choose a positive rational vector \(g\) with positive dot product against the coefficients by increasing that coordinate. Set \(h=ag/(B_vg)\). The denominator is positive, the normalization now holds, and the dot product stays positive, giving the required new gap.

Arc maximality forbids *any* strict witness for \(N\), so in particular it forbids a common one. The converse is not needed and was not proved. Both orientations of each missing edge must pass the resulting prohibition. Reversal can also be tested: its matrix is \(M^\top\), it has strict witness \(B^\top\mathbf1\), and it has the same order and arc count. Reversing an insertion interchanges \(K,L\) and preserves \(c\).

**Empty-\(L\) exclusions.** When \(L=\varnothing\), the prohibition is exactly
\[
 B(K,j)\ \ge\ c B_{vj}+\mathbf1[j=u]\qquad\text{for every }j .
\]
Thus \(K=\varnothing\) is impossible. Summing over \(j\) and writing \(s_i=\sum_jB_{ij}\) gives \(\sum_{k\in K}s_k\ge c s_v+1\). A singleton \(K=\{k\}\) forces \(s_k>s_v\). More generally, if every \(v\) in some nonempty \(H\) has such a cut with \(\varnothing\ne K\subseteq H\) and \(|K|\le c\), take \(v\) maximizing \(s_v\) in \(H\). Then \(\sum_{k\in K}s_k\le c s_v\), a contradiction.

Turn 6 exactly enumerated oriented graphs up to relabeling by marking every permutation of each ternary edge assignment. It tested the strongly connected representatives in both the original and reversed graph. The exclusion columns are disjoint, with the empty-set exclusion tested first.

| Order | All representatives | Strong tournaments | Excluded by \(K=L=\varnothing\) | Additional singleton cycle | Survive these tests, nontournament |
|---:|---:|---:|---:|---:|---:|
| 3 | 7 | 1 | 0 | 0 | 0 |
| 4 | 42 | 1 | 1 | 0 | 2 |
| 5 | 582 | 6 | 53 | 0 | 17 |
| 6 | 21,480 | 35 | 3,781 | 18 | 398 |

The larger \(|K|\le c\) trap added no exclusions through order six. A checkable singleton-cycle example has out-sets, in order,
\[
\{1,3,4\},\quad\{5\},\quad\{0,3\},\quad\{4\},\quad\{2\},\quad\{0\}.
\]
Test insertions from \(1\) to \(2,3,4\). The only predecessor of \(1\) is \(0\), which already reaches all three targets within two steps, so every \(L\) is empty. Since \(R_1=\{5,0\}\), all three coefficients are \(c=1\), and the private sets are respectively \(\{3\},\{4\},\{2\}\). The cuts demand \(s_3\ge s_2+1,\ s_4\ge s_3+1,\ s_2\ge s_4+1\).

**What stalls.** There is an exact limitation on using the insertion inequalities without the inverse identities. For any family of cuts, call a matrix *blocking* if the right-hand side of the boxed criterion is false for each cut, using the transposed matrix for reversed cuts. There exists a nonnegative blocking matrix with all row and column sums at least one **iff** there are rational vectors \(x,y\ge1\) satisfying just the empty-\(L\) sum inequalities forward and in reverse, respectively.

For necessity take row and column sums, using the empty-\(L\) cut. The lower bounds are valid for actual inverses because, for example, \(1=(BM)_{ii}=\sum_j B_{ij}M_{ji}\le\sum_jB_{ij}\); \(MB=I\) gives the column bound. For sufficiency put \(B_{ij}=x_i y_j\). With \(L\ne\varnothing\), every entry is at least one, so \(a\le0\) and the insertion is automatically blocked. With \(L=\varnothing\), multiply \(\sum_{k\in K}x_k\ge c x_v+1\) by \(y_j\ge1\) to get the required entrywise bound. The transpose works with \(x,y\) interchanged. The row and column sums meet their lower bounds as well. For a concrete limitation, on the directed four-cycle every diagonal insertion has singleton \(K,L\), in both directions. The all-ones matrix blocks all of them, yet \(M\mathbf1=0\), so it cannot be an inverse.

This last equivalence is a **paper result**, not a compiled theorem: turn 7 failed in `outer_blocks` because the addition lemma put the common summand on the wrong side. The intended replacement is `exact (add_le_add (le_refl (q.c * (x q.v * y j))) hd).trans h`; it was not rerun. The line is useful for template exclusions, but the result explains why dirty cuts alone cannot finish it after relaxing \(MB=BM=I\).

**Checked Lean text.** The complete dependency blocks are turn 3 and turn 5 verbatim; turn 1 is already included in turn 5. Below are the proved graph identity, inverse criterion, and cut with their proof text. The graph helpers through `signed_eq_reach` are from turn 3; `dot`, `dot_pos`, `normalized_test`, `Common`, and `normalize_common` are from turn 5. All three declarations below compiled without `sorry`; the enumeration and the marginal equivalence are not asserted as Lean proofs.

```lean
namespace MaxArcInsertion

theorem insertion_difference {V : Type} [Fintype V] {r : V → V → Prop}
    (h : IsOriented r) {u v : V} (hne : u ≠ v) (huv : ¬ r u v)
    (hvu : ¬ r v u) (i j : V) :
    Problem.signedNeighbor (insertArc r u v) i j - Problem.signedNeighbor r i j =
      ((1 + bit (v ∈ secondNeighbors r u)) * bit (i = u) - bit (i ∈ L r u v)) *
        bit (j = v) - bit (i = u) * bit (j ∈ K r u v) := by
  classical
  rw [signed_eq_reach (oriented_insert h hne hvu), signed_eq_reach h, reach_insert,
    mem_second_reach h, mem_L, mem_K h]
  by_cases ei : i = u <;> by_cases ej : j = v
  · subst i
    subst j
    by_cases hs : reach r u v <;> simp [insertArc, bit, huv, h.loopless, hs]
  · subst i
    by_cases hs : reach r u j <;> by_cases hf : r v j <;>
      simp [insertArc, bit, ej, h.loopless, hs, hf]
  · subst j
    by_cases hs : reach r i v <;> by_cases hf : r i u <;>
      simp [insertArc, bit, ei, h.loopless, hs, hf]
  · simp [insertArc, bit, ei, ej]

theorem common_insertion_iff {V : Type} [Fintype V] [DecidableEq V]
    (M N B : V → V → ℚ) (u v : V) (L K : Finset V) (c : ℚ)
    (hu : u ∉ L) (hb : ∀ i j, 0 ≤ B i j)
    (leftInv : ∀ x i, dot (B i) (fun j => dot (M j) x) = x i)
    (rightInv : ∀ x i, dot (M i) (fun j => dot (B j) x) = x i)
    (update : ∀ x i, dot (N i) x = dot (M i) x +
      (if i = u then c * x v - ∑ j ∈ K, x j else 0) -
      (if i ∈ L then x v else 0)) :
    let a := 1 - ∑ l ∈ L, B v l
    let t := c - ∑ k ∈ K, ∑ l ∈ L, B k l
    Common M N ↔ 0 < a ∧ ∃ j, 0 < t * B v j +
      a * ((if j = u then 1 else 0) - ∑ k ∈ K, B k j) := by
  classical
  let p (i : V) := ∑ l ∈ L, B i l
  let d (j : V) : ℚ := (if j = u then 1 else 0) - ∑ k ∈ K, B k j
  let shift (h : V → ℚ) (j : V) : ℚ := (if j ∈ L then 1 else 0) + h j
  have nz (i : V) : ∃ j, 0 < B i j := by
    by_contra! hn
    have hz (j : V) := le_antisymm (hn j) (hb i j)
    have he := leftInv (fun _ => 1) i
    simp [dot, hz] at he
  have hf : Finset.univ.filter (fun j => j ∈ L) = L := by ext j; simp
  have sh (h : V → ℚ) (i : V) : dot (B i) (shift h) = p i + dot (B i) h := by
    simp only [dot, shift, p, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, ← Finset.sum_filter, hf]
  have dh (h : V → ℚ) : dot d h = h u - ∑ i ∈ K, dot (B i) h := by
    have ht : (∑ i ∈ K, dot (B i) h) = dot (fun j => ∑ i ∈ K, B i j) h := by
      unfold dot
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    rw [ht]
    simp [dot, d, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have tail (h : V → ℚ) : c + h u - ∑ i ∈ K, dot (B i) (shift h) =
      (c - ∑ i ∈ K, p i) + dot d h := by
    simp_rw [sh]
    rw [Finset.sum_add_distrib, dh]
    ring
  change Common M N ↔ 0 < 1 - p v ∧ ∃ j, 0 < _ * B v j + (1 - p v) * d j
  rw [← normalized_test (B v) d (1 - p v) (c - ∑ i ∈ K, p i) (hb v) (nz v),
    normalize_common M N v]
  constructor
  · rintro ⟨x, _, xv, hm, hn⟩
    let h (i : V) := dot (M i) x - if i ∈ L then 1 else 0
    have hh (i : V) : 0 < h i := by
      by_cases hi : i ∈ L
      · have ne : i ≠ u := fun e => hu (e ▸ hi)
        simpa [h, update, ne, hi, xv] using hn i
      · simpa [h, hi] using hm i
    have eh : shift h = fun i => dot (M i) x := by funext i; simp [shift, h]
    have xb (i : V) : dot (B i) (shift h) = x i := by rw [eh]; exact leftInv x i
    have ev := sh h v
    rw [xb, xv] at ev
    have et := tail h
    simp_rw [xb] at et
    have gu : h u = dot (M u) x := by simp [h, hu]
    rw [gu] at et
    have hp := hn u
    rw [update] at hp
    simp [xv, hu] at hp
    exact ⟨h, hh, by linarith, by linarith⟩
  · rintro ⟨h, hh, ev, et⟩
    let x (i : V) := dot (B i) (shift h)
    have sp (i : V) : 0 < shift h i := by
      by_cases hi : i ∈ L <;> simp [shift, hi] <;> linarith [hh i]
    have mx (i : V) : dot (M i) x = shift h i := rightInv _ i
    have xv : x v = 1 := by dsimp only [x]; rw [sh, ev]; ring
    refine ⟨x, fun i => dot_pos (hb i) (nz i) sp, xv, fun i => (mx i).symm ▸ sp i, ?_⟩
    intro i
    rw [update, mx, xv]
    by_cases ei : i = u
    · subst i
      have e := tail h
      change c + h u - ∑ j ∈ K, x j = _ at e
      simp [shift, hu]
      linarith
    · by_cases hi : i ∈ L <;> simp [shift, ei, hi] <;> linarith [hh i]

theorem emptyL_cut {V : Type} [Fintype V] [DecidableEq V]
    (M N B : V → V → ℚ) (u v : V) (K : Finset V) (c : ℚ)
    (hb : ∀ i j, 0 ≤ B i j)
    (leftInv : ∀ x i, dot (B i) (fun j => dot (M j) x) = x i)
    (rightInv : ∀ x i, dot (M i) (fun j => dot (B j) x) = x i)
    (update : ∀ x i, dot (N i) x = dot (M i) x +
      (if i = u then c * x v - ∑ j ∈ K, x j else 0))
    (forbid : ¬ Common M N) (j : V) :
    c * B v j + (if j = u then 1 else 0) ≤ ∑ k ∈ K, B k j := by
  by_contra! hs
  apply forbid
  apply (common_insertion_iff M N B u v ∅ K c (by simp) hb leftInv rightInv
    (by simpa using update)).mpr
  have pos : 0 < c * B v j + ((if j = u then 1 else 0) - ∑ k ∈ K, B k j) := by
    linarith
  simpa using (show (0 : ℚ) < 1 ∧ ∃ z, 0 < c * B v z +
    ((if z = u then 1 else 0) - ∑ k ∈ K, B k z) from ⟨by norm_num, j, pos⟩)

end MaxArcInsertion
```
