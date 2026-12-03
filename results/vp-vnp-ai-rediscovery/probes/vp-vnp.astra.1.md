**As far as I know, VP versus VNP remains open.** I know of no accepted proof in either direction. Over a field of characteristic zero, the permanent is VNP-complete, so a superpolynomial lower bound for its unrestricted arithmetic circuit size would prove \(\mathrm{VP}\ne\mathrm{VNP}\). A polynomial-size circuit family for it would prove equality. In characteristic two, the permanent equals the determinant, so it is already in VP; that fact does not settle VP versus VNP there.

For the \(n\times n\) permanent, the best lower bound I know for **unrestricted fan-in-two arithmetic circuits** is only \(\Omega(n^2)\): the output depends on all \(n^2\) entries. Stronger bounds depend on the model:

| Model | Known lower bound |
|---|---|
| Monotone arithmetic circuits over the nonnegative reals | \(2^{\Omega(n)}\) gates (Jerrum and Snir) |
| Multilinear formulas | \(n^{\Omega(\log n)}\) formula size (Raz) |
| Determinantal representations over \(\mathbb C\) | Matrix dimension at least \(n^2/2\) when the matrix entries are affine linear forms (Mignon and Ressayre) |

CUTOFF: June 2024
