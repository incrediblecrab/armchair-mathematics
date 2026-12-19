REPORT:

**No counterexample.** For both \(w=9\) and \(w=10\), the maximum gain of the window-plus-exterior-ear construction is **exactly zero for every \(n\ge16\)**. The maximum limiting score \(3\sum_A L-\sum_{N(A)}L\) is also zero for both widths.

An explicit tie is \(A=\{a:(v_0,v_2)\in a\}\) for the window \(v_0,\ldots,v_{w-1}\). The singleton trace \(\{(v_0,v_2)\}\) occurs, so a retained trace must contain that same ear. The construction therefore gives exactly the \((v_0,v_2)\)-star. At \(n=16\) it adds **534,888** triangulations outside the exterior-ear star and removes **534,888**, leaving **742,900** members.

**Exact upper-bound computation.** Write \(C(A)\) for the traces meeting every member of \(A\). I counted the retained star layer on \(C(A)\), so a trace disjoint from several selected traces was charged only once. If all traces in \(A\) share a chord \(h\), the family lies in the union of the stars of \(h\) and the exterior ear. Those chords are noncrossing, so Theorem 1.10 of the second paper bounds the family by the larger star, at most the ear-star size.

For the remaining families, set \(q=n-w\) and \(t=n-16\). Multiplying \(G(A)\) by the positive factor
\[
\frac{(q-2)!(q+w-1)!}{(2q-3)!}
\]
gives a polynomial of degree at most \(w-1\). The integer search excluded a positive coefficient in **every degree** for every \(A\) with no common chord. For each coefficient, it bounded outsider weight by partitioning candidates into classes from which at most one trace could be selected. It removed a candidate or pair when this bound plus the weight of all still-compatible star traces could not beat the star. In the hardest case, \(w=10\) at \(n=16\), the 4,708 candidates of size at least four were eliminated in six rounds when searched on their own. All 153 branches with a smallest selected trace of size one, two, or three closed within three rounds.

Thus this hypothesis is ruled out, not merely unsuccessful at the sampled sizes. The computation favors Kalai’s conjecture but does not bound unrestricted intersecting families.
