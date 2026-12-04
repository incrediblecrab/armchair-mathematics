REPORT:
**No counterexample.** For every \(k\ge6\) and every coprime \(0<v<w\le10^{24}\), the only pair satisfying all ten square anchors is the benchmark \((w,v)=(5,1)\). At the first target, \(k=6,\ N=57\), it has exactly 12 square indices: \(0,1,2,5,7,12,15,22,26,35,40,51\). A counterexample needs 13.

**Direct search.** Up to \(w=10^7\), the primitive Pythagorean parametrization gave 1,591,578 nonbenchmark pairs satisfying indices \(0,1,2\). After curvature and modular filtering, 279,909 \((w,v,k)\) triples remained. Exact `isqrt` tests left 10 after requiring \(P_k^-\), and **none** after also requiring \(P_{k-3}^-\).

**Certificate for \(w\le10^{24}\).** Off the benchmark, the four integer roots \(f(j)=\sqrt{a+qP_j^-}\), \(j=k-3,\ldots,k\), have a nonzero integer third difference because \(f'''\) has strict constant sign. Bounding its magnitude gives \(1<(27/4)w^{5/4}/(k-3)^4\), hence \(k\le50{,}971{,}330\). For each \(k\) in that range, the modular computation counted odd primes \(p\le1600\) for which the anchors rule out \(p\mid a\) and allow only \(q/a\equiv0,24\pmod p\). Every such prime divides \(q(q-24a)\). Across all 50,971,325 values of \(k\), the minimum sum of \(\lfloor\log_2 p\rfloor\) was 416, first attained at \(k=49{,}522{,}319\). A nonbenchmark solution would therefore require
\[
2^{416}\le |q(q-24a)|<24w^4\le24\cdot10^{96}<2^{324},
\]
a contradiction.

The ten-anchor deformation looks unpromising: at \(k=6\) alone, the prime-product test using \(p\le12{,}000\) excludes even \(w\le10^{60}\). These exclusions do not settle larger heights or progressions that omit an anchor, so they do not prove the conjecture.
