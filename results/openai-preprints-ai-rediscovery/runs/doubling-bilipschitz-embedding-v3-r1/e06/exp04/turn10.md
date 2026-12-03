REPORT:
Neither `answer_P` nor `answer_notP` is proved. The boundary-distance recursion is exact for the tested edges. It also detects a genuine compatibility obstruction: with just **two shared vertices**, an entire family of bags can be infeasible in dimension one even though every \(m\)-bag subfamily is feasible, for arbitrarily large \(m\). The example has a sharp distortion threshold, but it embeds isometrically in the plane.

**Exact boundary recursion.** `boundary_patch` (turn 3) and `BagDP.Tree.solve_iff` (turn 4) compiled. At a graft with root bags \(B_l,B_r\), the state \(M\) is feasible precisely when the left subtree accepts \(M\) and there is a right state \(N\) agreeing with \(M\) on every squared distance in \(B_l\cap B_r\).

The forward gluing step is the substantive direction. Running intersection puts every vertex shared by the two subtrees in \(B_l\cap B_r\). To align their realizations, fix the shared vertices one at a time. If the current and desired positions of the next vertex are distinct points \(a,b\), every previously fixed vertex is equidistant from \(a,b\), by equality of the boundary matrices. Reflection in their perpendicular bisector fixes all those vertices and sends \(a\) to \(b\). After alignment, take the left map on the left subtree and the aligned right map elsewhere. This preserves every tested distance in both subtrees. Conversely, restricting a global realization supplies both child states. No affine-independence or nondegeneracy assumption on the separator is needed.

For a nonempty bag, the local test on a hollow matrix \(M\) can be written using an anchor \(o\) and \(k\)-coordinate vectors \(A_i\):
\[
2\langle A_i,A_j\rangle=M_{io}+M_{jo}-M_{ij}.
\]
Putting \(i=j\) gives \(\|A_i\|^2=M_{io}\), so subtraction recovers \(\|A_i-A_j\|^2=M_{ij}\). Conversely, subtracting the anchor from any realization gives these factors. This is the PSD, rank-at-most-\(k\) test without computing eigenvalues. `BagGram.factor_iff` elaborated in turn 5; that block as a whole did **not** exit cleanly because of subsequent unsuccessful `#check`s. For algebraic edge intervals, all variables on a finite tree can therefore be taken over finite real matrices with polynomial constraints. The Lean recursion proves the feasibility equivalence, not an implementation of quantifier elimination.

In particular, if every bag of source points has affine rank at most \(k\), its exact copy in \(\mathbb R^k\) has the *source* matrix on each separator, so all copies glue regardless of depth. The Lean texts for `BagCoordinates.affine_bag_copy`, the orthogonal-residual variant `seam_edge_certificate`, and `BagDP.Tree.certificates_solve` are in clean turn 7. This preserves bag distances; it does not assert anything about a pair absent from every bag.

**A sharp two-vertex test.** Take a unit source spine and one vertex per page, at distance \(R_i\ge 1/2\) from both spine endpoints. Test the spine and both edges of each page, with normalized distortion interval \([1,D]\). In a line realization the spine endpoints can be put at \(0,z\), with \(1\le z\le D\). A page is feasible exactly when
\[
z\le(D-1)R_i
\quad\text{or}\quad
2R_i\le z\le2DR_i.
\]
Indeed, a vertex outside the spine segment has two distances differing by \(z\); when the first inequality holds, \(x=-R_i\) works. A vertex inside has two distances summing to \(z\); when the second pair of inequalities holds, \(x=z/2\) works. Since \(2DR_i\ge D\), each page rejects exactly the **open** gap \(((D-1)R_i,2R_i)\) inside \([1,D]\). Thus infeasibility means the gaps cover the entire spine interval, not merely that one chosen spine length fails.

For \(N\ge1\), set \(R_i=(N+i+1)/(2N)\), \(0\le i\le2N\). The checked exact threshold is
\[
\operatorname{Fits}(R,D)
\quad\Longleftrightarrow\quad
(3-D)N\le D-1
\quad\Longleftrightarrow\quad
D\ge 3-\frac{2}{N+1}.
\]
At or above threshold, \(z=1\) works for all pages. Below threshold, for any \(z\in[1,D]\) choose \(i=\lfloor N(z-1)\rfloor\). Then \(0\le i\le2N\) and \(z<2R_i\le z+1/N\). The strict threshold inequality gives \(D-1<(3-D)Nz\), hence \((D-1)(z+1/N)<2z\). Thus \((D-1)R_i<z<2R_i\): this particular page rejects \(z\).

Here is the compiled threshold lemma, with the helper declarations from `Problem.BookBoundary` in turn 9:

```lean
theorem grid_threshold (D : ℝ) (hD : 1 ≤ D) (N : ℕ) (hN : 0 < N) :
    Fits (radius N) D ↔ (3 - D) * (N : ℝ) ≤ D - 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · intro fit
    by_contra! hgap
    have hd : D < 3 := by
      by_contra! h
      have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hn.le
      linarith only [hgap, hh, hD]
    exact grid_excludes D hD hd N hN hgap fit
  · intro hc
    apply (fits_iff _ _ (fun i => by linarith [radius_half N hN i]) hD).mpr
    refine ⟨1, le_rfl, hD, fun i => Or.inl ?_⟩
    unfold radius
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hc, mul_nonneg (sub_nonneg.mpr hD)
      (show 0 ≤ (i.val : ℝ) by positivity)]
```

`BookBoundary.unbounded_page_witness` also compiled in turn 9. Its witnesses are explicit: take \(N=4m\) and \(D=3-1/(2m)\). The full grid fails because \((3-D)N=2>D-1\). But the \(m+1\) candidate spine lengths \(1+a/m\), \(0\le a\le m\), all lie in \([1,D]\). Every radius is at most \(2\), so each open rejection gap has width \((3-D)R_i\le1/m\) and excludes **at most one** candidate. Any \(m\) pages leave a common candidate. This rules out a bound independent of \(D\) on how many pages one must inspect to witness incompatibility, even with a separator of size two.

A further exact consequence of the page formula, not separately formalized, is that for \(1<D<3\) **some** choice of \(n\ge1\) pages is infeasible iff
\[
D(D-1)^n<2^n.
\]
In logarithmic spine coordinates the interval to cover has length \(L=\log D\), and every rejection interval has length \(h=\log(2/(D-1))\). A cover by \(n\) open intervals requires \(nh>L\), strictly because the endpoint \(0\) must be interior to one interval. Conversely, if \(nh>L\), choose left endpoints \(tL/n-\delta\) for \(0\le t<n\), with \(0<\delta<h-L/n\). Consecutive intervals overlap, the first starts below zero, and the last ends above \(L\). The corresponding radii \(e^{tL/n-\delta}/(D-1)\) are all greater than \(1/2\). This gives the stated strict criterion, including the feasible equality case.

**Limit for \(P\).** These books can all be realized with spine endpoints \((\pm1/2,0)\) and page vertices \((0,\sqrt{R_i^2-1/4})\). They are uniformly doubling: disjoint radius-\(r/4\) disks about an \(r/2\)-separated set in an \(r\)-ball fit in a radius-\(5r/4\) disk, giving at most \(25\) centers, and a maximal such set supplies the open half-radius cover. Yet the planar identity already preserves **all** pairs exactly. This family is therefore exhausted as a negative example. The recursion remains useful for testing other families, but I obtained neither empty root states at \(k=D=j\) with fixed doubling bound nor a reason that doubling forces feasible states controlling all pairs.
