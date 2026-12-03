**As far as I know, VP versus VNP remains open.** I know of no accepted proof in either direction, and I cannot verify developments after my cutoff. Over a field of characteristic other than 2, the permanent is VNP-complete: polynomial-size arithmetic circuits for it would prove VP = VNP, while a superpolynomial circuit lower bound would prove VP ≠ VNP. In characteristic 2, the permanent equals the determinant, so that completeness argument does not apply.

For the \(n\times n\) permanent, the lower bound depends on the computational model:

| Model | Lower bound I know |
|---|---|
| Unrestricted arithmetic circuits with fan-in two | \(\Omega(n^2)\) gates, because the output depends on all \(n^2\) entries. I know of no superlinear bound in the number of entries. |
| Monotone arithmetic circuits over the nonnegative reals | \(2^{\Omega(n)}\) gates (Jerrum and Snir). This bound relies on the absence of cancellation. |
| Multilinear formulas | \(n^{\Omega(\log n)}\) size (Raz). This is a formula bound, not an unrestricted circuit bound. |
| Determinants of matrices of affine linear forms, in characteristic zero | Matrix dimension at least \(n^2/2\) (Mignon and Ressayre). This measures determinantal complexity, not gate count. |

CUTOFF: June 2024
