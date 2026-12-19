REPORT:

**No ten-prime counterexample exists at \(N=57\).** The finite reconstruction found no projected collision between distinct pairs of square terms, without imposing a cutoff on the step or the roots. Since 13 hits force such a collision by the 13-label lemma, a normalized ten-prime step has at most 12 hits.

Let \(T=q/c^2\), with \(c=2\) for the normalized even step and \(c=1\) otherwise. Ten distinct primes require \(T\ge 6{,}469{,}693{,}230\). Deleting the two smallest full prime powers gave these exhaustive cases:

| Switch pattern | Exact result |
|---|---|
| Neither switches | Every distinct-pair solution requires \(T\le 9{,}828{,}225\). |
| Opposite directions | Of 261 deleted-power pairs, 88 passed the size bound. Only four divisor choices survived the prime constraints; none gave an integral \(H\) in the allowed range. |
| One switches or both switch together; nonzero factor product | The 42,714 gap triples gave 641,761 positive reduced-ratio occurrences. None met the ten-prime and smallest-power constraints. The largest reconstructed \(R\) was 891, an output rather than a cutoff. |
| Same cases; zero factor product | The shared endpoint forced the larger deleted power to be at most 7. Across all 2,380 gap triples, the largest coprime \(RPC\) was \(132{,}191{,}010\), below the ten-prime minimum. |

Thus **zero candidate windows** survived. Direct square testing of \(1+24i\) for \(0\le i\le56\) gave exactly the 12 indices \(0,1,2,5,7,12,15,22,26,35,40,51\); the next hit is \(i=57\), outside the window.

The reconstruction hypothesis succeeds as an exclusion. Combined with the earlier reported exclusions, any winner for \(52\le N\le57\) must have **at least eleven distinct primes** in its normalized step: the benchmark stays at 12 throughout, and a shorter winning window extends to length 57. This supports the conjecture in that range but does not settle it.
