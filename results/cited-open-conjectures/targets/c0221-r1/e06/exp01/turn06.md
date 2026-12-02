REPORT:

**The spanning hypothesis is false, but the missing relations do not disprove Conjecture 1.1.** For \(G(3,4)\) at weight \((8,7)\), ordered column residues \((0,0,1,2)\), the antisymmetric \((12)\)-sector has **eight** classical relations unexplained by \(\ker\Phi\) and Koszul multiples. All eight lift at formal \(q\).

Exact ranks over \(\mathbb Q\), with gap \(=\operatorname{rank}\Phi-\operatorname{rank}C-\operatorname{rank}(\Phi K)\):

| Block | Shape of \(C\) | \(\operatorname{rank}\Phi\) | \(\operatorname{rank}C\) | \(\operatorname{rank}(\Phi K)\) | Gap | Harmonic dimension, classical and formal |
|---|---:|---:|---:|---:|---:|---:|
| \(S_5\) sign, \((2,2,2)\) | \(7\times3\) | 3 | 3 | 0 | 0 | 4 |
| \(S_5\) sign, \((3,2,2)\) | \(23\times21\) | 21 | 18 | 3 | 0 | 5 |
| \(G(3,4)\), swap \(+\) | \(411\times879\) | 775 | 408 | 367 | 0 | 3 |
| \(G(3,4)\), swap \(-\) | \(351\times651\) | 576 | 344 | 224 | **8** | 7 |

**Rebuildable quotient representatives.** In the swap-minus block, use orbit-projected monomials with \(B_1<B_2\) lexicographically. Sort target labels \(B\) lexicographically and domain slots \((d,B)\) by \((|d|,d,B)\). Each slot raises column \(j\) by \(d\), summed over \(j\); sorting the first two columns contributes the swap sign, and equal columns give zero. For \(\Phi\), retain the raised column as a mark when projecting. Scan \(C\) left to right modulo \(65537\), swapping in the first available nonzero pivot row and eliminating below. The resulting ordered pivot rows \(R\) and columns \(J\) give a \(344\)-minor equal to \(34992\bmod 65537\).

Writing \(E_J\) for coordinate inclusion, define over \(\mathbb Q\)
\[
v_h=e_h-E_J C_{R,J}^{-1}C_{R,h}.
\]
A quotient basis is given by the zero-based slots
\[
h=519,\ 549,\ 581,\ 582,\ 609,\ 610,\ 631,\ 636.
\]
For example, slot \(519\) is \(d=(3,3)\), \(B=((0,0),(1,2),(1,0),(3,2))\). Appending the eight \(\Phi v_h\) to \(\Phi K\) gives a nonzero \(232\)-minor, \(61365\bmod 65537\), whereas \(\Phi K\) has exact rank \(224\). Thus the gap is witnessed by actual relations, not just a generator count.

**Why there is no formal loss.** For the antisymmetric transpose pencil \(U(q)=C+qL\), each raise from column \(B_j\) has coefficient \(1+q|B_j|\). Exact integer elimination gave rank \(344\) at **every** \(q=0,1,\ldots,345\). Every \(345\)-minor has degree at most \(345\) and vanishes at these \(346\) distinct values, so it vanishes identically. The classical pivot minor gives the reverse bound: the formal rank is exactly \(344\). In particular,
\[
v_h(q)=e_h-E_J U(q)_{R,J}^{-1}U(q)_{R,h}
\]
is regular at zero, specializes to \(v_h\), and solves **all** rows. The eight classes therefore have no obstruction at any order. The proposed span is insufficient as a general proof strategy; the conjectured equality holds in all four tested blocks.
