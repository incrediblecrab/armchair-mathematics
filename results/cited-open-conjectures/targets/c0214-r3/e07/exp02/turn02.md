REPORT:

**No counterexample.** For both shapes with \(\mu=(6)\), every singleton slope computed from fillings matched its signed cofactor integral exactly. The total slopes are positive, and an independent strict-chain computation found every nonconstant coefficient positive in both filling polynomials.

| Omitted set \(S\) | Pivot \(i\) | \(D'_S(0)\), \(\lambda=(11,7,5,4,3)\) | \(D'_S(0)\), \(\lambda=(11,7,5,4,3,2)\) |
|---|---:|---:|---:|
| \(\varnothing\) | — | \(1/110\) | \(1/110\) |
| \(\{1\}\) | 3 | \(-283/40040\) | \(-283/40040\) |
| \(\{2\}\) | 4 | \(-5/4004\) | \(-5/4004\) |
| \(\{3\}\) | 5 | \(-3/10010\) | \(-3/10010\) |
| \(\{4\}\) | 6 | not applicable | \(-1/15015\) |
| Each \(S\) with \(\lvert S\rvert\ge2\) | — | \(0\) (4 classes) | \(0\) (11 classes) |
| **Total \(F'(0)\)** | | **\(19/40040\)** | **\(7/17160\)** |

I classified fillings by which heights \(t+1+h\) were absent from the free diagonal heights \(i+e_i\). Splitting off the largest \(k-1\) labels gave exact counts by threshold-ideal DP. I interpolated each class at \(t=k,\ldots,k+d\) and checked one additional point. Independently, the cell posets had 420 and 471 ideals, respectively. Counting chains of \(h\) strict, not necessarily saturated, inclusions from the empty to the full ideal gave \(C_h\); expanding \(F(t)=\sum_{h=1}^d C_h\binom{t}{h}\) recovered both totals and verified coefficient signs through degrees 24 and 26.

Appending the final part \(2\) leaves every earlier singleton slope unchanged and subtracts exactly \(1/15015\) through the new pivot. Thus there are no compensating cofactor sign errors in these cases. The results support the proposed signs, not a refutation; they do not prove the conjecture in general.
