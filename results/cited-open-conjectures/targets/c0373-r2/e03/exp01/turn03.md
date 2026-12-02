REPORT:
No counterexample on the proportional shoulder. For every \(n=2^p\) with \(11\le p\le64\), all eight integers \(k\) within four of \((2-\sqrt2)n\) first crossed below \(q=3/8\) at exactly depth \(p-2\). All 15,768 tested ratios \(q_d(k)=(L^dP_n)_{k-1}(L^dP_n)_{k+1}/(L^dP_n)_k^2\) were strictly between zero and one.

| Depth | Certified enclosure for \(10^{15}q_d(k)\), all tested \(p,k\) | Enclosure at \(p=64\) |
|---|---:|---:|
| \(p-3\) | \([482421611692608,\ 482606628652045]\) | \([482606628652044,\ 482606628652045]\) |
| \(p-2\) | \([232730921792395,\ 232909158018893]\) | \([232909158018892,\ 232909158018893]\) |

At \(n=2048\), direct evaluation of the integer sum followed by exact \(L\)-iteration gave \(\lfloor10^{15}q_9(1202)\rfloor=232743943692001\), the maximum on the window. Across all 54 sizes, the enclosures used integer outward rounding on the normalized alternating sum and the exact neighboring-ratio recurrence. At every tested depth the unique window maximizer was one of the two integers bracketing \((2-\sqrt2)n+(3+\sqrt2)/2\). The transition ratios approached the predicted \(e^{-(3+2\sqrt2)/8}\) and \(e^{-(3+2\sqrt2)/4}\).

**This shoulder is ruled out as the site of a first failure for the tested sizes.** Once \(q_d(k)\le3/8\), the local bound \(q_{d+1}(k)\le(3/5)^2=9/25<3/8\) preserves the margin while the intervening rows remain nonnegative. This favors the conjecture but does not certify the untested sites or exponents \(p>64\).
