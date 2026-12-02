REPORT:

No counterexample occurs at any of the three specified pairs. The exhaustive reversal search found **only \(H=F\)** in each case, which certifies that all three non-cyclotomic parts are irreducible over \(\mathbb Q\).

| \((n,m)\) | Totient gap \(g\) | \(\gcd(\Phi_n+\Phi_m,x^g-1)\) | Degree after stripping | Last depth with multiple prefixes |
|---|---:|---|---:|---:|
| \((1047,1735)\) | 688 | \(1\) | 1384 | 356 |
| \((1059,2443)\) | 1384 | \(x^4+1\) | 2084 | 361 |
| \((2419,2491)\) | 72 | \(x^4+1\) | 2388 | 146 |

The search was exhaustive because \(H(1)=16\), \(\sum_i h_i^2=20\), and \(h_0=2\) force \(\sum_{i>0}h_i(h_i-1)=2\). Thus exactly one nonconstant coefficient is \(-1\) or \(2\); all others are binary. At depth \(j\), the coefficient of \(x^j\) in \(HH^*=FF^*\) fixes \(h_j+2h_{D-j}\) from the previously assigned coefficients, where \(D=\deg F\). Enumerating every allowed pair left exactly one completion per input, equal to \(F\). No alternative \(H\) remained for a gcd test.

A split could not escape this search: by Lemma 3.1, every non-cyclotomic irreducible factor of these unequal-totient sums is nonreciprocal. After \(x\mapsto -x\), these factors divide \(F\). Its monic factors have positive constant terms because \(F\) has no nonnegative real root. Since \(F(0)=2\), a split would therefore supply a nonreciprocal factor with constant term \(1\); reversing it would give an admissible \(H\ne F\). The equal-prime-sum collision produces temporary branches, not a split, in these three cases. This supports Nicol’s conjecture but does not settle the full family.
