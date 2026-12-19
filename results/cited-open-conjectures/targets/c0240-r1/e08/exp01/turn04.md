REPORT:

**No counterexample for any base order \(h\le 24\).** The exact maximum of \((2^b-1)|I|-|N|\) was **zero for every one of the 153,333 affine classes** of nonempty proper patterns \(B\), including all 34,618 classes with complement size 9 or 10. The empty and full patterns also give zero.

For every class, the search verified a \(b\)-dimensional binary space whose projection onto each translate of \(B\) is bijective, using the dual space when the basis was found on the complement. Cyclic matrices certified 45,382 classes; other matrices certified the remaining 107,951. Two distinct states in the same coset differ somewhere on **every** translate of \(B\), so they are incompatible. Each selected state therefore forces \(2^b-1\) distinct neighbors in its own coset, with no double counting. The family of all supersets of \(B\) attains equality. Consequently the proposed recurrence satisfies \(2^b f_m\le q^m-|R|^m\le q^m\) for every \(m\ge1\).

**The lift also cannot produce the first counterexample at a larger order.** In fact, if \(\alpha\) is the maximum base-family size, the exact optimum of the proposed objective is \(2^b\alpha-q\), for any \(h\). To see this, take the largest subclass of \(R\) with a fixed trace on \(B\) and adjoin it to \(I\). The resulting family has size at least \(|I|+|R|/2^b\), and every pair *agrees* on a translate of \(B\).

Coordinate upward compression preserves this agreement property: if a moved word now disagrees at the compressed bit with an unmoved zero-word, that zero-word already had a one-mate. The one-mate and the moved word’s preimage therefore agreed on a translate avoiding that bit. After compression to an upfamily, \(S\cup(G\setminus T)\) and \(T\) agree exactly on \(S\cap T\), so the family is translate-intersecting. Hence \(2^b|I|+|R|\le2^b\alpha\); equality is attained by a maximum base family, for which \(R\) is empty.

Thus a positive objective would already certify a strict win **at the base order itself**. The hypothesis is ruled out throughout the requested range; the general conjectured bound remains unresolved.
