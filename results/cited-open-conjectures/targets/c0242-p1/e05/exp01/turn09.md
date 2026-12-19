REPORT:

No counterexample exists in the tested family: **for every odd \(8193\le n\le32767\), every profile satisfying \(F(n-k)=1-F(k)\) has deficit at most two.** This rules out the proposed construction throughout the range, not Conjecture 1.1 in general.

Of the 12,288 odd sizes, 4,641 were settled by the paper’s prime bound. At each of the remaining 7,647, the exact search excluded simultaneous vanishing of the two even half-moments. Odd centered moments vanish by reflection, so the two equations are exactly the deficit-four test. The stronger conclusion “at most two” follows because \(q_F(n-X)=1-q_F(X)\): after centering and subtracting \(1/2\), the polynomial is odd, so its degree is odd and its deficit is even.

A short reproducible exclusion is **\(n=8437\)**. Modulo \(8431\), the two equations reduce to the binomial row \(r=6\). Their absolute sums are bounded by \(64\) and \(384\), respectively, so both must vanish over the integers. With \(\sigma_0=1\), put \(A=\sigma_0+\sigma_6,\ B=\sigma_1+\sigma_5,\ C=\sigma_2+\sigma_4\). The equations are
\[
A+6B+15C+20\sigma_3=0,\qquad 3A+8B+5C=0.
\]
The only sign solution is \((A,B,C,\sigma_3)=(2,-2,2,-1)\), forcing \(\sigma_k=(-1)^k\) through \(k=6\). Now \(8437=2\cdot4217+3\). Modulo \(4217\), the zeroth half-moment reduces to
\[
\underbrace{\sum_{k=0}^3\binom3k(-1)^k}_{0}
+2(\sigma_{4217}+3\sigma_{4218}).
\]
Its possible values are \(-8,-4,4,8\), none zero.

The same distinction between a modular survivor and an actual candidate mattered at **\(n=31445\)**: the first prime left 260,625 normalized prefixes, the next left one, and the final two center-prime checks left 4,444 extensions and then **zero**. No unfinished search was counted as an exclusion.
