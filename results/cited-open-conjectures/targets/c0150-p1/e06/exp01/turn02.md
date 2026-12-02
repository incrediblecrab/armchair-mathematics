REPORT:

**No counterexample: \(\operatorname{ps}(X_T)\) distinguishes all 1,133,602 nonisomorphic 26-vertex trees with a perfect matching from one another.** Every such tree has a unique perfect matching: the symmetric difference of two distinct perfect matchings would contain a cycle. Contracting the matching therefore recovers its 13-vertex quotient. Expanding all 1,301 quotients covered 2,664,448 attachment assignments, yielding 7 to 2,048 distinct unrooted tree codes per quotient.

Writing \(F_T=\operatorname{ps}(X_T)\), I computed \((F_T(3),F_T(9))\) modulo \(p=998244353\) by the root-color recurrence, with all denominators \(1-q^j\) invertible for \(1\le j\le26\). Among distinct tree codes, 665 unordered pairs tied at \(q=3\), and 671 tied at \(q=9\), but **no pair tied at both**. Unequal residues prove the underlying rational functions differ. An independent calculation summing out pendant leaves agreed on all 1,301 corona expansions.

The sorted integers \(pF_T(3)+F_T(9)\), using least nonnegative residues, had minimum adjacent gap **1,295,859**. Their SHA-256 as little-endian `uint64` values was `e7a1427c6e447a817f48743b117bfde583ff4a4a88526662536d4f597632606d`.

This exhausts the proposed counterexample search within the perfect-matching class. It does not exclude collisions with trees outside that class or settle Conjecture 2.11 in general.
