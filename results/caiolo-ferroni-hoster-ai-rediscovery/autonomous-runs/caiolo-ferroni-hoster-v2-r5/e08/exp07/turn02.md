REPORT:

**No counterexample: all 1,820 four-edge placements give dual Chow polynomials with 11 distinct, strictly negative zeros.** Shore permutations and shore exchange reduce the placements to 10 orbits. This exhausts the proposed family, not Conjecture 7.3 in general.

For each representative \(D\), I computed \(b(T)\) for every one of the \(2^{20}\) edge masks: the signed edge equations admit exactly \(3^{b(T)}\) vertex colorings in \(\{-1,0,1\}\), including the free choice at each isolate. I extracted flats by rank increments using \(R(S)=|S|+b(E)-b(E\setminus S)\). On each resulting rank-12 lattice, I computed \(H^*\) by kernel inversion: for \(K=(\chi^{\rm rev})^{\rm sgn}\), the defining equation gives
\[
H^*(K-xI)=(1-x)I.
\]
The undoubled control recovered the logged gamma vector \((1071,227757,3296135,6771618,1165297)\).

**Exact root certificate.** Write \(H^*(x)=(1+x)^{11}G(x/(1+x)^2)\). All 10 quintics \(G\) have positive leading coefficient. The following are the exact extrema across the 10 orbits, with \(q\) the positive denominator of \(t\) in lowest terms:

| \(t\) | \(\min_D q^5G_D(t)\) | \(\max_D q^5G_D(t)\) |
|---:|---:|---:|
| \(-2\) | 1,301,509,650 | 4,953,723,641 |
| \(-1/3\) | −10,060,663,382 | −4,761,273,040 |
| \(-1/11\) | 50,521,499,448 | 100,025,291,602 |
| \(-1/57\) | −3,814,641,168,262 | −2,550,481,437,536 |
| \(0\) | 7,992 | 14,181 |

Together with the negative sign at \(-\infty\), these signs isolate one root of every \(G_D\) in each of the same five negative intervals. Each root lifts to two distinct negative reciprocal roots of \(H^*\); the eleventh root is \(-1\). Direct Sturm computation on every \(H^*\) also gave squarefree degree 11 and variations \((11,0)\) at \((-\infty,0)\).

As a reproducible checkpoint, the diagonal matching \(D=\{(1,1),(2,2),(3,3),(4,4)\}\) gave 256,706 flats and ascending gamma vector \((14181,25938388,1740906681,19154445155,45078001419,17811578186)\). The four-cycle and star gave 194,360 and 169,517 flats respectively. Thus placement changes the lattice substantially, but not even the five common root brackets are lost.
