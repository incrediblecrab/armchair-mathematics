REPORT:

**No counterexample to Conjecture 1.6.** The weighted embedding of \(Q_{15}\) has its unique largest contraction at distance \(13\), beating both endpoints. But it mixes two adjacency eigenspaces. For the actual \(\theta_1\) embedding of \(Q_d\), equation (2) gives \(R_i=i\), uniquely maximized at \(d\).

To reproduce the control, use vertices \(x\in\{-1,1\}^d\) and coordinates \(\prod_{s\in S}x_s\), scaled so their squared coefficients total \(1/3\) on singletons and \(2/3\) on triples, uniformly within each weight. At Hamming distance \(i\), the total weight of characters that change sign is
\[
P_i=\frac{i}{3d}+\frac{2}{3}\frac{i\binom{d-i}{2}+\binom i3}{\binom d3}.
\]
The mixed inner product is \(1-2P_i\). At \(d=15\), the exact scores \(\widetilde R_i=i^2P_1/P_i\) satisfy
\[
\widetilde R_{13}=\frac{8281}{229}
\;>\;\widetilde R_{14}=\frac{686}{19}
\;>\;\widetilde R_{15}=35.
\]

The reversal persists: writing \(G_j=((d-2)/j)^2P_j-P_{d-2}\), exact simplification gives
\[
G_{d-1}=\frac{d^2-15d+10}{3d(d-1)^2},\qquad
G_d=\frac{2(d^2-7d-6)}{3d^2(d-1)}.
\]
Both are positive exactly when \(d\ge15\). Yet \(P_{i+1}-P_i\ge (d-8)/(3d(d-2))>0\) for \(d>8\): the mixed inner products strictly decrease. The weight distribution also attains the minimum possible factorial moment at its mean: \(\mu=7/3,\ \nu=4\), with \(\nu-3(\mu-1)=\mathbb E[(W-1)(W-3)]\ge0\) for odd \(W\).

Thus positivity of the Gram matrix, cube geometry, and strict decrease do **not** force an endpoint maximum. The decisive distinction is spectral: a weight-\(h\) character has adjacency eigenvalue \(d-2h\), so only singletons belong to \(\theta_1=d-2\). Their cosine sequence is \(u_i=1-2i/d\). This family is an exact control, not a graph witness.
