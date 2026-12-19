REPORT:

The odd-weighted prism hypothesis is **ruled out for every \(n=4^a\ge4\)**. Every weighting gives a cut of weight \(n\bmod 2n\), hence a \(7n\)-term zero sum. This family supplies no counterexample to the conjecture.

At \(n=4\), I fixed both left-rail vertices in each column to side zero. This makes the columns independent: a forward rail crosses exactly when its right-rail vertex is on side one. Of the \(4^9\) odd weightings of one column, 35,840 missed residue 4 under this restriction. But **all \(4^{18}\) weightings of two columns reached every residue modulo 8**. Setting the third column to zero therefore gives a weight-\(4\bmod 8\) cut for all \(4^{27}\) weightings of the expanded triangular prism.

The same restriction rules out larger exponents. The four free vertices in a column induce a path. Modulo 4 their cut weight is
\[
\sum_{i=1}^4 d_i x_i+2\sum_{i=1}^3 x_ix_{i+1},
\]
where each \(d_i\) is odd because the vertex has three incident odd weights. Enumerating all 16 coefficient patterns and all 16 side assignments gave **at least two assignments in every residue modulo 4**, for every pattern.

Let \(A_i\subseteq C_{2n}\) be the restricted cut weights of column \(i\). Their sumset \(S\) consists of attainable cut weights. Quotient by the stabilizer of \(S\), and let \(h\) be its index. If \(h\ge4\), then \(4\mid h\), so every \(A_i\) still has at least four images in the quotient. Kneser’s sumset theorem gives \(|S/H|\ge 1+3b=2n+2>h\), impossible. Index 2 is also impossible: each column reaches both parities, so the quotient sumset would be full rather than have trivial stabilizer. Thus \(S=C_{2n}\).

In particular, take a cut \(J\) of weight \(n\bmod 2n\). Its cycle-basis columns cancel, and \(|J|\) is even. Adjoin \((7n-|J|)/2\) private pairs; this is between zero and \(4n-2\) since \(|J|\le9b=6n+3\) and \(n\ge4\). The resulting subsequence has length \(7n\) and last-coordinate sum \((7n+\sum_{e\in J}w_e)/2\equiv0\pmod n\), exactly as required.
