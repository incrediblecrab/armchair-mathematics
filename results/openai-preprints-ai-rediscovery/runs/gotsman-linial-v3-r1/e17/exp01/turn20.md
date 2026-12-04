REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The reconstruction does exclude the proposed near-two-fiber regime as a source of new records.** For two fixed decoded pivot points and \(k>2d\), the bound is
\[
\frac{\sqrt{k}\,W_k}{d\rho}\le 12+36\sqrt2\,\delta K_{n-d}.
\]
Thus \(\delta\le1/128\) excludes a new record above \(24\), without assuming \(P\). There is also a stronger rigidity result: **if the same two pivot points contain the hits on every doubleton fiber and \(\delta<1/4\), then every fiber is a doubleton.**

**Reconstruction and tail bound.** Write \(x\) for the \(d\) pivot signs, \(y\) for the other signs, \(c\ne0\) for the top pivot coefficient, and \(\chi(x)=\prod_jx_j\). The signed weights \(w_y(x)=\chi(x)p(x,y)/(2^dc)\) sum to one. Their moment against \(\prod_{j\in T}x_j\) has residual degree at most \(|T|\): summation retains only terms of \(p\) whose pivot monomial is the complement of \(T\).

Let \(a,b\) be the decoded points and choose a distinguishing coordinate with \(a_i=1,b_i=-1\). On a doubleton fiber, the two weights sum to one and their difference is \(A_i(y)=\sum_xw_y(x)x_i\). Assigning weights \((1\pm A_i)/2\) to \(a,b\), zero elsewhere, and multiplying by \(2^dc\chi(x)\) therefore reconstructs the **value** of \(p\), not just its sign (`pvRecover`, turn 1). Call the resulting score \(q\). The exact ternary-sign identity compiled as:
```lean
theorem pvGatedError (a b : ℝ) :
    vcG a - vcG b = vcG ((a-b)^2 * a) - vcG ((a-b)^2 * b) := by
  by_cases h : a = b
  · simp [h]
  · simp [pvGate, sub_ne_zero.mpr h]
```

Let \(s\) be the number of hits in a fiber. Since \(s\ge1\), \(\mathbb Es=2\), and \(\delta=\Pr[s=1]\), we have \(\mathbb E(s-2)_+=\delta\) and \(\alpha=\Pr[s>2]\le\delta\). On \(s\ne2\) the expected actual hit count is \(2\delta+2\alpha\); the expected decoded hit count there is at most \(2(\delta+\alpha)\). Both gates vanish on \(s=2\). Their **combined** mean support is consequently at most \(8\delta/2^d=4\rho\delta\), where \(\rho=2^{1-d}\).

Put \(r=k-d\). Peeling the pivot bits gives \(W_k(f)\le\mathbb E_xW_r(f_x)\) by the two-point Walsh identity (`psPeel`, `psSlice`). On each pivot slice \(q\) is affine, so both gated scores have degree at most \(3d\); multilinearization does not increase degree. Their tails are therefore bounded using \(K_{n-d}\). Only two pivot slices contribute to the decoder tail, each with the affine ternary-sign bound \(2\sqrt2/\sqrt r\) from the research log. Squaring the three-term decomposition costs a factor of three:
\[
\sqrt r\,W_k\le3\bigl(2\sqrt2\,\rho+3dK_{n-d}\cdot4\rho\delta\bigr).
\]
Since \(k<2r\), this gives the displayed record bound. The slicing, three-term estimate, scalar bound, and cutoff compiled in turn 5 (`psGateBudget`, `psRecordBound`, `psRecordCutoff`); these are component lemmas, not an end-to-end theorem about arbitrary `p`.

**Why a fixed pair is rigid.** Each coordinate other than \(i\) obeys a relation \(u=v\) on the decoded pair, where \(u=x_j\) and \(v\) is a constant sign or \(\pm x_i\). Fix one such relation. Its signed first-moment discrepancy \(J=\sum_xw_y(x)(u-v)\) is affine and vanishes on doubletons. A nonzero degree-\(D\) cube polynomial is nonzero on at least a \(2^{-D}\) fraction of the cube (`pjPolynomialFloor`, turn 14). Since \(\Pr[s\ne2]\le2\delta<1/2\), \(J\) vanishes everywhere. In particular every singleton obeys the relation.

Next the signed mass on the wrong side is \(M=(1-\sum_xw_y(x)uv)/2\), of degree at most two. It vanishes on \(s\le2\), so its support fraction is at most \(\alpha<1/4\). The same floor gives \(M=0\). There must therefore be at least one correct hit in every fiber, since the total signed mass is one. Wrong hits occur only for \(s\ge3\), where their count is at most \(s-1\le2(s-2)\). Their mean count is at most \(2\delta<1/2\). But substituting \(x_j=-v\) leaves a degree-at-most-\(d\) score on \(n-1\) bits. Even one wrong hit would imply at least \(2^{n-1-d}\) wrong hits overall, or mean count at least \(1/2\) per fiber. Thus there are none. Imposing all the relations leaves only \(a,b\); the mean of two forces exactly two hits everywhere. Turn 15 compiled this counting argument as `prFixedRelation` under the three support-floor hypotheses.

**After low-slope freezing.** A useful way to avoid guessing the two moving locations is to test every actual hit against the row relation
\[
(1-A_i^2)(x_j-A_j)-(M_{ij}-A_iA_j)(x_i-A_i)=0,
\qquad M_{ij}=\sum_xw_y(x)x_ix_j .
\]
Substitution verifies it at either atom of any signed two-atom measure, and also at a singleton. Multiplying the row by \(p\) costs at most three degrees. Its support is confined to hits on \(s>2\), of mean count \(\delta+2\alpha\le3\delta\). A nonzero degree-\((d+3)\) product would have mean count at least \(1/8\) per fiber. Hence for \(\delta<1/24\) every row vanishes at every hit (`paRowAtAtom`, `paRowDegree`, `paRowVanish`, turn 9).

Freeze the at most \(10d\) residual bits on which the low-slope first moments depend. If some frozen \(A_i=t\ne\pm1\), the row determines every hit coordinate from \(x_i\); there are at most two hits, and a singleton cannot have that first moment. On these fibers the exact ternary sign is
\[
\operatorname{sgn}_0(p)=p\big/\left|2^dc(1+x_it)/2\right|.
\]
The inverse magnitude takes only two values and hence is affine in \(x_i\) (`pxFrozenSign`, `pxFrozenPolynomial`, turn 12). If instead all first moments are pinned at \(\pm1\), the fiber cannot be a doubleton: at a separating coordinate its two nonzero weights would give a first moment different from both signs. Such fibers thus carry at most \(4\delta/2^d=2\rho\delta\) of actual support. Peeling the frozen and pivot bits, \(h\le11d\) in total, leaves zero tail on the nonpinned slices for \(k>22d\). Charging only the pinned slices to the previous record gives normalized ratio at most \(2\sqrt2\,\delta K_{n-h}\), not an additive error proportional to \(\sqrt k\,\delta\).

**Verification limit and remaining gap.** Turn 18 returned no compiler artifact. Turn 19's two-pivot \(1/8\) refinement is paper-only: its block exited with a tactic error in `dqLocal`. The example there has fiber sizes \(1,2,2,3,2,2,2,2\); it illustrates failure of doubleton rigidity at \(\delta=1/8\) for *moving* pairs, not failure of \(P\).

The line works when the two-hit decoder or the small exceptional-support budget is available. It does not show that a general tail witness has either property. In particular a tie-free degree-\(d\) score has \(2^d\) hits in every pivot fiber, not mean two for \(d>1\). No estimate here contracts the previous-dimension record in that regime, and no divergent witness was constructed.
