REPORT:

No counterexample. **The maximum deficit in the proposed Thue–Morse block family is exactly 1 at each of the ten parameter pairs.** This rules out the hypothesis for the specified parameters, not the unrestricted conjecture.

I computed the integer columns for \(E_r=\sum_k\binom nk\varepsilon_k k^r\) and matched their signed sums modulo \(1{,}000{,}000{,}007\). Across the nine non-prime-excluded sizes, the search covered **3,239,313,408** sign assignments. **None satisfied even \(E_0=E_1=0\) modulo that prime**, so none could have four zero integer moments. The automatic cancellation modulo \(p\) held in every column. As a reproduction check, at \(n=8703\) the all-\(+1\) vector gave residues \((0,209619231,316154625,373590664)\).

At each searched size, exactly \(2^{(p+1)/2}\) assignments passed \(E_0=0\) modulo the search prime. These are precisely the reflection-symmetric \(v\): reflection cancels \(E_0\) over the integers for all of them, and their count exhausts the modular survivors. Since \(E_r=2m_r(F)\) for \(r<n\), these profiles have deficit 1 and every other searched profile has deficit 0. All are nonconstant because \(F(0)\ne F(2p)\). At the skipped pair \((31,11)\), \(n=63487\) is itself prime, so the paper’s prime bound gives deficit at most 1; the all-\(+1\) vector attains it by the same reflection.
