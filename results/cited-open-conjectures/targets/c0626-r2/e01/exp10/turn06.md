REPORT:

No counterexample was found. The seven-type sparse template is ruled out for **every** dyadic \(q\ge8\). The 32-type Boolean template is ruled out at **\(q=8,16\)** for arbitrary tag multiplicities. For this group the \(2\)-group formula gives \(D(G)=1+3(q-1)+2=3q\), so the test was exactly whether \(N_{3q}=0\) at length \(6q-1\).

**Sparse support.** Enumerating the common-parity triples \(y\) gave the following minima over all admissible capacity profiles. Each feasible selection vector \(s\) contributed \(\prod_i\binom{m_i}{s_i}\) to the indexed count.

| \(q\) | Capacity profiles | Minimum feasible selection vectors | Minimum \(N_{3q}\) |
|---:|---:|---:|---:|
| 8 | 7 | 33 | 4,744,772,165 |
| 16 | 462 | 186 | 63,288,073,507,479,950,794,665 |

The all-exponent certificate uses one more finite check. Ignoring tags at \(q=8\), **every** one of the 1,716 vectors \(b\in\{0,\ldots,7\}^7\) of sum 42 admitted at least 22 distinct 24-term zero-sum selection vectors. For \(q=8r\) with \(r\) even, the rounded capacities \(\lfloor m_i/r\rfloor\) are at most 7 and sum to at least \(\lceil41+6/r\rceil\ge42\). Trim them to sum 42 and take any certified selection. Multiplying its counts by \(r\) gives length \(3q\), makes the coordinate sums divisible by \(q\), and kills both binary tags.

**Boolean support.** A vertex with at least \(q+2\) terms always supplied a \(q\)-term zero sum in the local tag enumeration. With all vertex populations at most \(q+1\), there were 3,200 projected selection vectors of length \(q\) or \(3q\) at \(q=8\), and 26,048 at \(q=16\). For two mixed vertices at each of the three possible distances, an interior selection at both existed in **all** 1,714,888 eligible labeled populations at \(q=8\) and **all** 54,747,064 at \(q=16\). This lets the two vertices realize any required tag sum when their tag directions are independent, or when one uses at least three tags. The remaining cases—at most one mixed vertex, or all mixed vertices sharing one tag direction—had zero failures in the even-selection checks.

A \(q\)-term hit suffices here: after removing it, Lemma 2.1 on \(4q-1\) remaining terms gives a \(q\)-, \(2q\)-, or \(3q\)-term zero sum. Only the first case needs another application; then two disjoint \(q\)-term blocks are available and any of the three outcomes completes a \(3q\)-term hit. Thus the finite Boolean checks certify \(N_{3q}>0\), not merely \(N_q+N_{3q}>0\). The Boolean family at \(q\ge32\) remains unresolved; these results support, but do not establish, the conjecture.
