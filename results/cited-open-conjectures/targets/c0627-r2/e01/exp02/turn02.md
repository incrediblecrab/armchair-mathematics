REPORT:

The nine-point Boolean family is ruled out for **every** \(q=3^n\), \(n\ge2\). Every sequence in the family has a zero-sum subsequence of length \(4q\). This eliminates the proposed counterexamples, not the general conjecture.

At \(q=9\), all \(462\) supports and \(70\) multiplicity profiles per support were covered using \(35\) coordinate-permutation orbits. Among the \(32{,}340\) cases, the minimum indexed count was **\(N_{36}=56{,}208{,}618{,}704{,}184\)**. It was attained by extra-column bitmasks \((3,5,7,9,11)\) with multiplicities \((6,8,7,8,7)\), where bit \(i\) denotes coordinate \(i+1\) starting at bit zero. The count sums \(\prod_i\binom{8}{a_i}\prod_j\binom{m_j}{b_j}\) over feasible count vectors, so repeated copies are counted by index.

**Certificate for all exponents:** For each support matrix \(V\), the computation enumerated \(b\in\{0,\ldots,8\}^5\), set \(a=(-Vb)\bmod 9\) componentwise in \(\{0,\ldots,8\}\), and retained the pairs with \(\sum a_i+\sum b_j=36\). For **every** cap \(c\in\{0,\ldots,8\}^5\) with \(\sum c_j=32\), some retained pair had \(b\le c\). There were **zero failures** across \(462\cdot495=228{,}690\) support-cap pairs.

Now write \(q=9h\) and set \(u_j=\lfloor m_j/h\rfloor\). Each \(u_j\le8\), and \(\sum u_j>36-5=31\), so \(u\) dominates a tested cap \(c\) of sum \(32\). Its witness scales to \((ha,hb)\): the basis counts satisfy \(ha_i\le8h\le q-1\), the extra counts satisfy \(hb_j\le hu_j\le m_j\), the length is \(36h=4q\), and the coordinate sum \(h(a+Vb)\) vanishes modulo \(9h=q\). Thus \(N_{4q}>0\) throughout the family.
