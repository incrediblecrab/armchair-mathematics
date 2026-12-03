REPORT:

**The proposed Frobenius bound is false, but its failure does not refute (3).** Take \(G=K_{6,6,6,6}\sqcup K_4\). It has \(n=28\), \(\omega=4\), and \(\delta=111/196>9/16\). Exact computation gives
\[
\left\|A/n+4PM^2P\right\|_F^2-\frac9{16}=\frac{108}{2401}>0.
\]
The adjacency quotient on the eight independent parts has characteristic polynomial \((x-18)(x-3)(x+6)^3(x+1)^3\); the remaining 20 eigenvalues are zero. Thus \(s^+=18^2+3^2=333\), and the paper’s inequality has **positive slack \(D=21^2-333=108\)**.

The failure extends to \(K_{a,a,a,a}\sqcup K_{b,b,b,b}\). Put \(p=a/(a+b)\), \(q=1-p\), and \(z=pq\). On vectors constant on each component, \(A/n\) and \(J/n\) have quotients \(H=\tfrac34\operatorname{diag}(p,q)\) and \(U=\binom11(p,q)\). Outside this subspace, the corrected matrix has eigenvalue \((u^2-u)/4\) three times for each \(u\in\{p,q\}\), and otherwise zero. Taking the trace of the squared corrected quotient and adding those six squares gives
\[
\delta=\tfrac34(1-2z),\qquad
\left\|A/n+4PM^2P\right\|_F^2-\tfrac9{16}
=\tfrac{3z(65z-6)}{16}.
\]
Hence the witness fails throughout the eligible range \(6/65<z\le1/8\), while the actual slack is \(D=18ab>0\).

Connectedness does not rescue the witness: adding one edge between the two components of the 28-vertex example leaves \(\omega=4\) and gives witness excess \(18715/470596\). Exact quotient root isolation gives \(107<D<108\). The initial screens found no witness failures among 115,612 eligible complete four-partite size vectors or 13,651 eligible weighted \(KG(9,2)\) samples, but the explicit family rules out a universal flag certificate for this target. No counterexample to (3) was found.
