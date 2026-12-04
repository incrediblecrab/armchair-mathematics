REPORT:

All four configurations admit an exact local model. For both choices of \(W\), adding the fourth CHSH-tight rectangle preserves locality. In fact, each \(Z=UWV^T\) lies in the **relative interior** of its joint CHSH face, not on a further boundary imposed by the cross-correlations.

| \(W\) | Rectangles | Surviving sign matrices | Positive weights in certificate | Certified lower bound on every positive weight |
|---|---:|---:|---:|---:|
| \(\operatorname{diag}(4,3)/5\) | 3 | 256 | 34 | \(108783967307/10^{15}\) |
| \(\operatorname{diag}(4,3)/5\) | 4 | 2048 | 61 | \(96748557048/10^{15}\) |
| \(\operatorname{diag}(12,5)/13\) | 3 | 256 | 34 | \(36888942380/10^{15}\) |
| \(\operatorname{diag}(12,5)/13\) | 4 | 2048 | 61 | \(8285533948/10^{15}\) |

**Certificate.** For each support index list in the sandbox output, form \(B\) with columns \((1,\operatorname{vec}(st^T))\), flattening by rows. The indices are zero-based in lexicographic \((s,t)\) order with \(-1<+1\), after fixing \(s_1=1\) and retaining only strategies scoring \(+2\) on every rectangle. The weights are uniquely reconstructed as \(p=(B^TB)^{-1}B^T(1,\operatorname{vec}Z)\). The computation verified \(Bp=(1,\operatorname{vec}Z)\) exactly, including normalization, and certified the bounds above by rational enclosures of the radicals. For \(q\) rectangles, the \(q\) independent CHSH equalities leave affine dimension at most \((2q)^2-q\); the positive, affinely independent support attains that dimension in every case.

The sum \(F\) of the rectangle functionals attains **equality**, not violation: each rectangle contributes \(2(We)e^T+2(Wf)f^T=2W\) to \(U^TFV\), so \(\|U^TFV\|_F=2q=\beta_C(F)\). No separator exists for any of the four tested \(Z\). This rules out the proposed obstruction for these configurations; it does not decide Eq. (20) in general.
