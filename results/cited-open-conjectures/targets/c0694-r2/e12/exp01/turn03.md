REPORT:
No counterexample. At \(n=16\), **all eight collision-free five-pin packets with the prescribed \(H,K\) symmetry pass the exact Fourier test**. Two can also be glued across four shared pins without a collision. This leaves the family viable locally; it does not establish a tiling.

For each of the \(\binom{11}{4}^2=108{,}900\) ordered input/output four-set pairs, each published seed orbit contributes exactly 252 centers. Their union contributes **504 in every fiber**, with no exceptions.

The enumeration of \(H\backslash S_{11}/K\) gave 480 double cosets of size 83,160, of which 240 are even. Exactly 85 even cosets have no internal transposition-product collision, and exactly eight unordered pairs of them are mutually collision-free and give the required 166,320 centers. On this quotient the only active forbidden shapes are \((9,1,1)\) and its transpose \((3,1^8)\), each with multiplicity one. The two independent exact projector constraints rejected **none** of the eight pairs.

**Rebuildable gluing certificate.** Use labels \(0,\ldots,15\) and the recorded \(H,K\), both extended to fix \(11,\ldots,15\). Append \(12,13,14,15\) to each one-line seed below and take every \(hpk\). The first packet pins \(11\mapsto11\); the second pins \(0\mapsto11\); both fix \(12,\ldots,15\).

| Packet | Seed on labels \(0,\ldots,11\) |
|---|---|
| First | `(0,1,2,3,4,5,7,6,9,8,10,11)` |
| First | `(0,2,1,3,4,6,9,5,8,7,10,11)` |
| Second | `(11,0,2,3,4,5,8,6,9,10,7,1)` |
| Second | `(11,0,1,3,4,6,5,10,9,8,7,2)` |

For the 120 left transpositions \(t\), the 480 products \(tp\) of transpositions with these four seeds lie in **480 distinct \(H,K\) double cosets**. Each coset has size 83,160 by coprimality, and the transposition class is conjugation-closed. Thus the 332,640 centers give exactly \(480\cdot83{,}160=39{,}916{,}800\) distinct products, with zero internal or cross-packet collisions. In the tested alignment, 16 of 64 ordered packet pairs passed this check. The displayed union supplies only \(1/262{,}080\) of the even centers required for a tiling.
