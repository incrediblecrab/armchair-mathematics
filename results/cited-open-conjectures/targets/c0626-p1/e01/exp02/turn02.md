REPORT:

**Neither family contains a counterexample.** At \(k=\lceil D(G)/\exp(G)\rceil=5\), every tested capacity table has a zero-sum subsequence of the required length.

| Group | Sequence length | Target length | Capacity tables tested | Minimum indexed count |
|---|---:|---:|---:|---:|
| \(C_3^7\) | 29 | 15 | 241,128 | 9,756 |
| \(C_9^5\) | 85 | 45 | 704,496 | 2,326,423,244,859,903,448 |

The search was exhaustive. For each bridge residue choice, selecting \(x\) positive and \(y\) negative copies from capacities \((A,B)\) contributes \(\binom Ax\binom By\) indexed choices at length \(x+y\). I convolved these counts over the integers and independently recomputed both minima.

- **\(C_3^7\):** A minimizer starts with every signed capacity at 2, removes both positive copies of each of \(e_3,e_6,u\), and removes one negative copy of \(u\). Even this sequence has \(N_{15}=9{,}756\). Some tables leave only one viable bridge residue pair, but none eliminate all pairs.
- **\(C_9^5\):** A minimizer starts with every signed capacity at 8 and reduces the positive capacities of \(e_4\) and \((1,1,1,1,3)\) to 3 and 2, respectively. Every table leaves at least five viable bridge residues.

The all-zero bridge residue case always misses the odd target: it forces equal positive and negative selections in every direction. The nonzero bridge cases always supply the target. This rules out the proposed construction at both parameter choices; it does not settle the conjecture.
