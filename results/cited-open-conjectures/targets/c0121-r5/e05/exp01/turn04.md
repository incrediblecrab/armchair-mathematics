REPORT:

No counterexample. In the specified \(A_8\) seed, all **52,560** coordinate triples with eventually occupied flanks in the 16 tested deficit-six regions passed log-concavity for **every integer \(D\ge1\)**, across all five cyclic power assignments. The inequality was strict whenever both flanks were positive. Every tested slice restricted to its deficit region was also gapless and unimodal.

The all-power certificate uses the unique maximizing term of each Ptolemy expansion. After those terms are divided out, every departure costs at least one unit of deficit. Each retained coefficient is therefore a polynomial in \(D\) of degree at most six, determined exactly by its values at \(D=0,\ldots,6\). For every triple, \(C^2-LR\) was a nonzero polynomial with **nonnegative coefficients in \(D-6\)**. This certifies positivity for \(D>6\) without extrapolation; direct integer checks covered \(1\le D\le6\). The proposed degree reversal never occurred: \(\deg L+\deg R-2\deg C\) was zero in 52,215 cases, \(-1\) in 260, and \(-2\) in 85.

A rebuildable example explains the largest observed \(LR/C^2\) at \(D=64\). For the unrotated powers, let \(V=(-1,-2,0,3,-8,1,-5,-8)\). The **complete** \(x_8\)-slice with its first seven exponents fixed at \(D(V_1,\ldots,V_7)\) is
\[
x^{DV}(1+x_8)^{8D}.
\]
Indeed, the weight \((0,0,4,3,-2,2,2,0)\) ignores \(x_8\) and exposes one term in each of \(p_{13},p_{35},p_{57}\), and two terms differing by a factor of \(x_8\) in each of \(p_{79},p_{19}\). Their powers contribute \(3D+5D=8D\) binomial factors. At \(D=64\), the center exponent \((-64,-128,0,192,-512,64,-320,-507)\) gives
\[
(L,C,R)=\left(\binom{512}{4},\binom{512}{5},\binom{512}{6}\right)
=(2{,}829{,}877{,}120,\ 287{,}515{,}515{,}392,\ 24{,}295{,}061{,}050{,}624).
\]
Here \(LR/C^2=845/1016\); its limit at this offset is \(5/6\), also the largest limiting ratio among the tested triples.

Increasing \(D\) cannot produce a failure in these regions. This rules out the tested near-vertex mechanism, not a failure deeper in the same Newton polytopes or in another seed.
