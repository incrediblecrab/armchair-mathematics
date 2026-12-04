REPORT:

**No counterexample in the proposed family.** On the specified cubic surface over \(\mathbb C\), the 27 conic pencils gave 298 distinct choices for \(A\): one zero class, 27 single pencils, and 270 distinct sums of two pencils, allowing repetition. At each degree all \(44{,}551\) unordered pairs passed the nefness and positive-intersection tests. None of the \(178{,}204\) comparisons gave a positive gap \(\Delta=n-H'_{r-2}(d,3)\).

| \(d\) | Range of \(\Delta\) | Equality pairs | Best \(\Delta\) with both \(A,B\ne0\) |
|---:|---:|---:|---:|
| 4 | \([-9,0]\) | 28 | \(-3\) |
| 5 | \([-16,0]\) | 28 | \(-4\) |
| 6 | \([-22,0]\) | 28 | \(-5\) |
| 7 | \([-29,0]\) | 28 | \(-6\) |

I computed \(n=(dH-A)\cdot(dH-B)\) and \(g=h^0((d-1)H-A-B)\) by stripping fixed lines of negative intersection, then using Riemann–Roch on the nef remainder. I compared \(n\) to the paper’s descending-lex tuple at one-based index \(r-2\), with \(r=\binom{d+3}{3}-n+g\). Equality occurred **only** for \(\{A,B\}=\{0,0\}\) or \(\{0,H-L\}\) for one of the 27 lines \(L\). In the latter case the tuple was \((2,d-2,0,0)\), giving exactly \(3d^2-2d=n\).

For a reproducible closest miss, let \(d=4\), let \(e_1,e_2\) be the first two exceptional classes and \(h\) the pullback of a plane line. Take \(A=0\) and \(B=(H-e_1)+(H-(h-e_1-e_2))\). Then \(n=32\), and the class computing \(g\) is \(H+h-e_2\), which is nef with square \(7\) and \(H\)-degree \(5\). Thus \(g=7\), \(r=35-32+7=10\), and \(\omega'_8=(2,0,2,0)\) gives \(H'_8=34\): a deficit of two, not an excess. The search is exhausted for the stated classes and degrees; it does not settle the conjecture outside them.
