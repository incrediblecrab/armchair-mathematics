REPORT:

**No counterexample in the specified range.** All 16 eligible equal-prime-sum pairs have an irreducible non-cyclotomic part over \(\mathbb Q\). Eight sums are themselves irreducible; the other eight become irreducible after removing the cyclotomic factors below.

For each pair, I computed \(C=\gcd(\Phi_n+\Phi_m,x^{hk}-1)\), which is the full cyclotomic part by Lemma 3.1. For the monic quotient \(R=(\Phi_n+\Phi_m)/C\), any rational factor degree must be a subset sum of the modular factor degrees at **every** prime tested. For all 16 quotients, the intersection was exactly \(\{0,\deg R\}\), using primes no larger than 11.

**Seed certificate.** For \((527,551)=(17\cdot31,19\cdot29)\), \(hk=24\), \(C=1\), and \(\deg R=504\). The irreducible factor degrees modulo 5 are \((47,68,111,278)\); modulo 7 they are \((2,3,24,33,442)\). In any rational split, the smaller factor has degree at most 252. Modulo 7 its degree is therefore at most \(2+3+24+33=62\). Modulo 5 the only positive possibility that small is 47, which is not a subset sum modulo 7. Thus the seed sum is irreducible.

| Exact cyclotomic part \(C\) | Pairs \((n,m)\) |
|---|---|
| \(1\) | \((407,527),(407,551),(527,551),(533,629),(731,779),(799,943),(851,899),(893,989)\) |
| \(\Phi_4\) | \((481,589)\) |
| \(\Phi_8\) | \((611,731),(779,851)\) |
| \(\Phi_{16}\) | \((559,703)\) |
| \(\Phi_4\Phi_{12}\) | \((473,533),(629,713)\) |
| \(\Phi_8\Phi_{24}\) | \((779,899)\) |
| \(\Phi_8\Phi_{40}\) | \((731,851)\) |

The equal prime sums prevent Theorem 7.1 from settling these pairs, but none produced a non-cyclotomic split. This exhausts the proposed bounded search, not the unbounded family or Nicol’s conjecture.
