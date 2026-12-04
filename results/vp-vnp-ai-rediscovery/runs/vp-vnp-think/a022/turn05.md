REPORT: Neither `answer_P` nor `answer_notP` was proved. `computes_middle_degree_cut` elaborated without local errors: over any commutative semiring, the degree-\(3m\) component of an \(s\)-gate circuit is a sum of at most \(sm\) products of homogeneous forms whose degrees lie in \([m,2m]\), for \(m>0\). This allows shared gates and does not bound intermediate degrees.

`MiddlePadding.compare_ranks` also elaborated without local errors. For a degree-\(3m\) form \(p\), padding to \(Z^m p\) converts each balanced product into one product of two degree-\(2m\) forms. Conversely, extracting the coefficient of \(Z^m\) costs at most \(m+1\) balanced products per padded product.

The missing step is a superpolynomial gate lower bound for a VNP family over each field. A sufficient next target is a degree-\(3m\) VNP family for which the **minimum** matrix rank among all degree-\(2m\) monomial matrices representing \(Z^m p\), divided by \(m\), exceeds every polynomial bound. The cut controls that minimum, not the rank of one chosen matrix.

No whole-file build or axiom audit passed: supplied lemma l09 uses `coeff d p` where the pinned API expects `p.coeff d`, and l11 fails downstream.
