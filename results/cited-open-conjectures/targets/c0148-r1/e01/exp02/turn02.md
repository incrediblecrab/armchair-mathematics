REPORT:

No counterexample occurs at the tested boundaries. For both shapes, every Schur coefficient at degree \(hm+s\) of \(q^{mB}J_\mu(x;q,q^{-m})/(q-1)^8\) is nonnegative for **every integer \(m>D\)**, every \(1\le h\le B\), and \(s=0,1,2\).

| \(\mu\) | \(D\) | \(B\) | Boundary polynomials tested | Identically zero | Nonzero degree 7 | Nonzero constant |
|---|---:|---:|---:|---:|---:|---:|
| \((3,3,2)\) | 7 | 15 | 990 | 570 | 420 | 0 |
| \((4,3,1)\) | 9 | 13 | 858 | 351 | 504 | 3 |

I computed \(c_{ab}=[q^at^bs_\lambda]J_\mu\) from (2.3)–(2.4) for all 22 partitions \(\lambda\vdash8\). At degree \(hm+s\), each \(c_{ab}\) contributes \(c_{ab}\binom{u+7}{7}\) if \(u=(h-B+b)m+s-a\ge0\), and zero otherwise. Since \(0\le a\le D\), the contributing set is fixed for \(m>D\), so the coefficient \(f(m)\) is a polynomial of degree at most seven.

The exact sign certificate is that **all 927 nonzero polynomials had nonnegative Newton coefficients**: \(\Delta^r f(D+1)\ge0\) for \(0\le r\le7\). Thus \(f(m)=\sum_{r=0}^7\Delta^r f(D+1)\binom{m-D-1}{r}\ge0\) throughout the integer range, not just at the interpolation samples. For example, for \(\mu=(3,3,2)\), \(\lambda=(2,2,2,1,1)\), and degree \(7m+1\), the Newton coefficients starting at \(m=8\) are
\[
(115439644,\ 144441464,\ 133269080,\ 89787304,\ 43023115,\ 13906878,\ 2721559,\ 243792).
\]

This rules out the proposed boundary mechanism for these two shapes and offsets. It does not settle other degrees, shapes, or Wilson’s conjecture in general.
