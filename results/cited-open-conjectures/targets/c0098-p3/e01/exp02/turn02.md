REPORT:

**No three-ray set is a counterexample.** Every set in the proposed family determines at least \(p+2\) directions. This bound is sharp within the family for every prime \(p\equiv1\pmod3\); it does not settle the conjecture for arbitrary nonplanar sets.

For \(A=\{0\}\cup\bigcup_{i=1}^3 C_i e_i\), the three axes each contribute one direction. Between axes \(i<j\), a difference from \(x e_i\) to \(y e_j\) has normalized direction \([e_i-(y/x)e_j]\). Its two nonzero coordinates identify the axis pair, so the exact count is
\[
D=3+\sum_{i<j}|C_j/C_i|.
\]
Fixing either \(x\) or \(y\) shows \(|C_j/C_i|\ge\max(|C_i|,|C_j|)\). Ordering the three sizes as \(a\le b\le c\), with \(a+b+c=p-1\), gives \(D\ge3+b+2c=p+2+(c-a)\). When all three radius sets equal the subgroup \(H\) of order \((p-1)/3\), each quotient is \(H\), so \(D=p+2\).

**Exact certificate at \(p=7\):** Take \(A=\{0,\pm e_1,\pm e_2,\pm e_3\}\). The affine determinant of \(0,e_1,e_2,e_3\) is \(1\bmod 7\), certifying nonplanarity. Normalizing all 21 unordered-pair differences gives the three directions \([e_i]\), each occurring three times, and the six directions \([e_i\pm e_j]\) for \(i<j\), each occurring twice. Thus there are exactly **9 directions**, not the 7 or fewer needed to refute the conjecture.

Exhaustive enumeration up to independent axis scalings and permutations gave minima \(8,9,17,15\) at \(p=5,7,11,13\), respectively. Direct pair enumeration also confirmed \(D=p+2\) for the subgroup construction at every prime \(p\equiv1\pmod3\) through \(97\).
