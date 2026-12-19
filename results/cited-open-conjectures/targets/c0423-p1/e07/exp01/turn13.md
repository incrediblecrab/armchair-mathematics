REPORT:

**No counterexample was found. Every integer \(2\le n\le 10^9\) was certified represented.** The signed-deficit criterion is exact, but neither the Shimura lift nor the bounds computed here settle every larger squarefree target.

The finite check tested whether \(20n+2-25w^2\) is a sum of two squares, using prime valuations. Every tested \(n\) had a successful slice with \(0\le w\le97\). Exactly one needed \(w=97\):
\[
145879384=P(-2458,4858,4761).
\]
Its first 97 slices all fail, yet its full counts are \((r_f,r_g,r_3)=(40464,39996,200448)\), giving \(-4d/r_3=-13/1392\), far from the miss value \(1\). The excluded control \(n=1\) does attain equality: \(t=22\), \((r_f,r_g,r_3)=(0,6,24)\). Its complete negative certificate is the single slice \(w=0\): \(22=2\cdot11\), with \(11\equiv3\pmod4\) of valuation one.

**Shimura certificate.** Put \(F=\operatorname{Sh}_1((\theta_f-\theta_g)/4)\). The unary component is zero: the only possible conductor and shift are \((5,1)\), and the required character fails at \(11\). At weight two and level 50, the Sturm bound is 15. Direct lattice counts for the lift, independent quaternary theta counts, and Euler coefficients of \(E:y^2+xy+y=x^3+x^2-3x+1\) all gave the same coefficients through that bound:
\[
(1,1,-1,1,0,-1,-2,1,-2,0,-3,-1,4,-2,0).
\]
Thus only the \(50\mathrm b1\) newform occurs. For squarefree \(s\), the common Hecke eigenvalues give \(\operatorname{Sh}_s(\theta_f-\theta_g)=d(s)F\), including when the lift vanishes. This determines \(d(sm^2)\) from \(d(s)\), **not** \(d(s)\) from the weight-two coefficients alone.

For squarefree \(t=20n+2\), write \(h=h(-4t)\). The incidence count and class-number formula give \(5r_f=12h+4d\). Also \(3r_f\le r_3=12h\), since a vector of norm \(2\bmod5\) has at most one coordinate divisible by 5. Hence \(-3h\le d\le2h\): **even the unsigned equality \(d^2=9h^2\) certifies a miss without sign ambiguity.** The primitive odd modular-symbol twist sums at \(t=2,22,42,62\) were exactly \(4,36,64,16\), respectively, equal to \(d(t)^2\) in all four local square classes.

**Bound and limitation.** The Petersson-norm and Mellin estimates gave the unconditional bound \(d(t)^4/t^2\le22106390187/10^8\). In particular, \(1000h\ge1286\sqrt t\) suffices for representation. Restricting the Fourier sums to their coprime support lowered 1286 to **723** for \(n\equiv16\pmod{21}\), \(n>5{,}000{,}000\), and to **638** for \(n\equiv2\pmod{21}\), \(n>100{,}100{,}000\). These are sufficient class-number tests, not numerical cutoffs valid for all targets.

In three samples selected to favor a large twist value, near \(n=10^7,10^8,10^9\), the largest signed deficits were respectively \(167/1737,\ 1093/21303,\ 128/3923\), against the required \(1\). That trend is numerical, not a bound. The evidence favors Sun’s conjecture; no \(n>1\) produced a full negative certificate.
