REPORT:

**No counterexample. The moving-socle test rules out shadows 10 and 11 in every characteristic** for the pure \((d,m,r)=(3,5,12)\) branch. In particular, the displayed shadow-11 flag is impossible. The displayed **cap** is not excluded.

Let \(p=\dim(R_1T)-25\), \(s=\dim K_L\), \(C=R/(L,T)\), and \(D=R/((T):L)\). Before imposing the moving-socle condition, the exact split \(D_3+C_4=45-p\) and the complete-intersection and reflected-link growth tests leave only these pairs:

| \(p\) | \(s\) | Possible \((D_3,C_4)\) |
|---:|---:|---|
| 10 | 2 | \((22,13)\) |
| 11 | 1 | \((23,11)\) |
| 11 | 2 | \((21,13),(22,12)\) |

All three shadow-11 pairs pass the ordinary split through the displayed terminal row. The new obstruction already occurs in degree four.

**Nonzero restriction.** Let \(e\) be the rank of \(K_L\) modulo generic \(L\). If \(e>0\), differentiating a local kernel section gives a nonzero quadratic socle class \(\bar q\) in \(C\). Thus \(C/(\bar q)\) has the same \(C_3,C_4\) and lies in a \((2,3,3,3)\) complete intersection. Its reflected link has degree-three and degree-four entries \(13-C_4\) and \(13-C_3=5-s\), respectively. If \(C_4\ge10\), the first entry is at most 3, so strict Macaulay growth forces the second to be at most 2. But \(5-s\ge3\). Hence **\(C_4\le9\)**, excluding every table entry without assuming \(e=s\).

**Zero restriction.** If \(e=0\), there is a moving \(L^2h\in T\). When \(\bar h\ne0\), the coefficient of \(t^2\) modulo \(L\) gives \(\bar h\bar v^2\in\bar T\) for every direction \(v\). Outside characteristic two these span ten cubics divisible by \(\bar h\). Since \(\dim\bar T\le11\), at most one more generator remains modulo \(\bar h\), contradicting height four. In characteristic two, the four coordinate squares annihilate \(\bar h\), giving \((C/\operatorname{Ann}_C\bar h)_3\le4\). Also \(C/(\bar h)\) is a quotient of a ternary cubic complete intersection, so its degree-four entry is at most 6. The exact split gives **\(C_4\le4+6=10\)**, again below every table entry.

The remaining case forces \(L^3\in T\) for generic \(L\), hence for all \(L\). The cubes span dimension 35 outside characteristics two and three, and 25 in characteristic two, all exceeding \(\dim T=12\). In characteristic three, \(T\) contains the five coordinate cubes. Modulo those cubes, the seven remaining cubics have seven distinct standard leading monomials. Enumerating all \(\binom{30}{7}=2{,}035{,}800\) pivot sets gave **minimum quartic shadow 18**, attained by 270 sets.

Together with the earlier exclusions below 10, this gives **\(p\ge12\)** and therefore \(b_4\le33\) for any realizable pure cap. The displayed cap has \(b_4=29\), so a different flag could still fit it. The paper’s lexicographic value is \(H'_8=117\); no 118-point certificate was found.
