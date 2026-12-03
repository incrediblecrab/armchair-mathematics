REPORT:

No counterexample exists among the **24,310 intervals** \(\mu\subseteq\lambda\subseteq(8,7,\ldots,1)\). For the proposed 18-cell shape \((8,6,5,3,2)/(4,2)\), strict-chain counts and an independent row-major descent count both gave \([t]\lvert\mathrm{ShPP}_{\lambda/\mu}(t-1)\rvert=347/120120>0\).

Among the 24,054 nonempty skew shapes, the linear coefficient was **positive for all 17,064 connected shapes** and **zero for all 6,990 disconnected shapes**. The smallest positive value was \(16/6435\), attained by the full staircase with \(\mu=\varnothing\).

The computation certifies **every coefficient**, not just the linear one. For the inclusion matrix \(Z\) of the 256 strict diagrams, I counted strict chains \(C_j=((Z-I)^j)_{\mu,\lambda}\) by summing over proper intermediate subdiagrams. With \(L=\operatorname{lcm}(1,\ldots,36)=144403552893600\), every integer
\[
L(\log Z)_{\mu,\lambda}=\sum_{j=1}^{36}(-1)^{j-1}(L/j)C_j
\]
was nonnegative. Sublevel diagrams of a filling form a chain of \(t\) weak inclusions, so its counting polynomial is the corresponding entry of \(Z^t=\exp(t\log Z)\). Its degree-\(k\) coefficient is therefore an entry of \((\log Z)^k/k!\), which is nonnegative.

This rules out the compact-shape hypothesis throughout the tested staircase. Any counterexample must have \(\lambda_1\ge9\); the unrestricted conjecture remains unresolved.
