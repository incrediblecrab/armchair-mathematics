**VP versus VNP remains open as far as I know.** I know of no accepted proof in either direction. Over a field of characteristic zero, the permanent family is VNP-complete: a polynomial-size arithmetic circuit family for the permanent would prove **VP = VNP**, while a superpolynomial lower bound for unrestricted arithmetic circuits would prove **VP ≠ VNP**.

For the \(n\times n\) permanent, the strongest **unrestricted** bounded-fan-in circuit lower bound I can state confidently is \(\Omega(n^2)\): all \(n^2\) entries must reach the output. That is only linear in the input size. I know of no \(n^{2+\varepsilon}\) lower bound for any fixed \(\varepsilon>0\).

Stronger bounds hold under restrictions. Jerrum and Snir proved a \(2^{\Omega(n)}\) lower bound for **monotone arithmetic circuits**, and Raz proved an \(n^{\Omega(\log n)}\) lower bound for **multilinear formulas**. For **determinantal complexity** over \(\mathbb C\), Mignon and Ressayre showed that representing the permanent as the determinant of an \(m\times m\) matrix of affine linear forms requires \(m\ge n^2/2\). None of these bounds separates VP from VNP.

CUTOFF: August 2025
