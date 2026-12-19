REPORT:

The hypothesis holds: **none of the 1,611,008 avoiding 27-point cores has an avoiding six-point extension**. Every core has exactly one avoiding five-point extension: it fills the five holes to complete an affine copy of the two full rows.

The computation covered all \(\binom{32}{5}=201{,}376\) hole masks in 194 affine symmetry orbits. Orbit sizes \(32,64,128,256,512,1024,2048\) occurred with multiplicities \(1,8,19,37,25,36,68\), respectively. For every mask, the eight-from-each-row parity equations had rank 24 on 27 lift bits. Enumerating the kernel gave exactly the eight lifts \(z(x,r)=a_r+s(x\bmod 2)\), with \(a_0,a_1,s\in\mathbb F_2\).

For each representative core \(A\), the exact subset-count DP tested extension sets \(E\) by requiring \(D^A_{16-|T|}(-\sum T)=0\) for every nonempty \(T\subseteq E\). The labeled counts of \((A,E)\), with \(E\) unordered, were:

| Added points | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Avoiding pairs \((A,E)\) | 1,611,008 | 46,747,904 | 179,325,440 | 99,688,960 | 8,055,040 | 1,611,008 | **0** |

Thus any 33-point counterexample at \(n=16\) must occupy **at most 26 of these 32 projected cells in every affine coordinate system**. This rules out the tested family, not the unrestricted conjecture.
