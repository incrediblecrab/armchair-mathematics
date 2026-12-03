REPORT:
No counterexample was found. **No unequal-totient sum \(\Phi_n+\Phi_m\) has a monic irreducible nonreciprocal octic factor with constant term \(1\), at any coefficient height.** This rules out the proposed octic route, not Nicol’s conjecture.

| Exact search stage | Pairs remaining |
|---|---:|
| Unequal totients, \(8<D=\max(\varphi(n),\varphi(m))<3020\) | 16,992,637 |
| Pair-specific resultant bound | 751,977 |
| Strengthened cofactor bound | 63,491 |
| Octic divisor possible modulo 2 | 42,609 |
| Octic divisor possible modulo both 2 and 3 | 11,843 |
| Nonreciprocal unit octic divisor over \(\mathbb Q\) | **0** |

The finite cutoff comes from the stated Mahler-measure bound, not a height assumption. The strengthened test used \(\Phi_t\mid 1\pm x^k\) with \(k\ge2\): if the cofactor has coefficient \(1\)-norm \(H_t\), then at a folded root of modulus \(\rho\), \(\lvert\Phi_t(w)\rvert\ge(1-\rho^2)/H_t\). The conjugate-pair product bound therefore requires \(2^{\varphi(t)-134}\le(cH_t)^{20}\) for **each** index. The largest totient left was 336. The modular sieves included all 128 and 2,187 monic constant-\(1\) octics respectively, including reducible and repeated-factor moduli.

**Every one of the 11,843 modular survivors had an irreducible non-cyclotomic part.** Exact division removed 9,090 cyclotomic factors from 6,389 sums, testing all orders dividing the totient gap by Lemma 3.1. After writing each remainder as \(B(x^s)\) and identifying sign substitutions, there were 5,894 distinct bases. For every base, intersecting the possible proper factor degrees from squarefree modular factorizations left the empty set; no prime above 41 was needed. Irreducibility lifts back to \(B(x^s)\): a nontrivial monic integral factorization would have a factor with constant term \(\pm1\), giving a unit root whose \(s\)-th power is a root of the irreducible \(B\) with constant term \(2\). That is impossible.

A separate octic reconstruction gave the same exclusion: of 173,926 nonreciprocal candidates, 3,143 passed divisibility at \(x=2\), 43 also passed at \(x=-2\), and **none** passed at \(x=3\). No candidate remains to certify as a split.
