I know of **no certified counterexample** from the pre-May-2026 literature. The strongest lead is **H2**: the rank-sequence invariant gives an independent, exact explanation for why the line histogram suffices. For **H1**, standard extension theory already gives a connected one-cross-edge example retaining both planes, so cross edges do not *always* force the third incidence. Neither fact settles the root question.

**H1 — Crapo’s modular cuts and a connected witness.** Crapo’s *Single-element extensions of matroids* (1965) gives precisely the correspondence needed: the flats that span the new element form a modular cut, and the least cut tests which further incidences are forced. The Fano/non-Fano characteristic obstruction and principal extensions are standard in Oxley’s *Matroid Theory* (2nd ed., 2011).

- For the **two-generator** search, the atom rejection is automatic. In the binary seed, the vector \(d_V=\sum_{i\in V}e_i\) lies on all three matching lines and is not parallel to any seed column. Its extension therefore supplies an atom-free modular cut containing the prescribed pair. The least cut is contained in that cut. This argument does **not** automatically apply after adding a third generator.
- An explicit surviving mask is **\(\{03\}\)**. Start with \(F_7\oplus F_7^{-}\) on the two sides, choosing the relaxed Fano line on the \(V\)-side to be \(p\) and the *unwanted* matching pair. Adjoin \(03\) by principal extension on the line spanned by \(02,23\). Deleting \(p\) gives exactly the one-cross-edge binary seed: in the direct sum, a set spans the binary column \(03=02+23\) precisely when it spans both summands \(02\) and \(23\). The triangle \(\{02,23,03\}\) connects the two sides. Thus a cut avoiding the unwanted matching line exists, and so the least cut avoids it too. More generally, **forcing is upward-closed in the mask**: a successful extension on a larger mask would restrict to one on every smaller mask.

**H2 — stressed hyperplanes, rank sequences, and exact packing.** Every nontrivial line of a simple rank-three matroid is a stressed hyperplane: relaxing it adds exactly the triples on that line as bases and leaves the other nontrivial lines intact. The relevant reference is Ferroni, Nasr and Vecchi, *Stressed hyperplanes and Kazhdan–Lusztig gamma-positivity for matroids*. Its gamma-positivity result concerns a **different polynomial**; the useful part here is the relaxation operation.

Derksen’s \(\mathcal G\)-invariant (2009) gives a second route to the proposed compression. For a permutation, record a \(1\) whenever the next element increases rank. Its word differs from the uniform word \(1110^{n-3}\) exactly when its first three points lie on one line \(L\). If \(|L|=s\) and the initial run on \(L\) has length exactly \(k\ge3\), the word and its multiplicity **for this line** are
\[
11\,0^{k-2}1\,0^{n-k-1},
\qquad (s)_k(n-s)(n-k-1)!,
\]
where \((s)_k\) is a falling factorial. No permutation is charged to two lines. Subtract the same multiplicity from the uniform word, then reverse and complement the words to pass to the dual. Bonin and Kung’s *The \(\mathcal G\)-invariant and catenary data of a matroid* connects these counts to maximal flat flags by size. This gives an independent flag-data check without identifying matroid duality with lattice order reversal.

For realization, use **edge-disjoint clique packing in \(K_n\)**, not just the global pair bound. A useful rejection test is to fix a largest requested block \(L_0\) of size \(m\). Every other block uses at least \(|L|-1\) points outside it, so necessarily
\[
\sum_{L\ne L_0}\binom{|L|-1}{2}\le \binom{n-m}{2}.
\]
Survivors admit an exact-cover formulation in the sense of Knuth’s *Dancing Links* (2000): cover each pair exactly once, allowing ordinary two-point lines to cover unused pairs, and enforce the prescribed block multiplicities.

**H3 — Brylawski’s parallel connection.** Brylawski’s *Modular constructions for combinatorial geometries* (1975) is the relevant construction; no common representing field is needed. The proposed deletion shortcut is valid here: every containing flat other than \(\{p\}\) contains a projective line through \(p\) on at least one side. Its remaining points still span \(p\), so deleting \(p\) loses only the singleton state. The Gaussian transition counts can therefore be multiplied side by side even in unequal characteristics.

An independent check on the resulting lattice is its ordinary characteristic polynomial. For summands \(M,N\), parallel connection followed by deletion–contraction gives
\[
\chi_{M\oplus_2N}(z)=
\frac{\chi_M(z)\chi_N(z)}{z-1}+\chi_{M/p}(z)\chi_{N/p}(z).
\]
For \(\mathrm{PG}(a-1,q)\), the factor is \(\prod_{i=0}^{a-1}(z-q^i)\); contraction drops the last factor. This checks the treatment of the gluing point, not real-rootedness. On the symbolic cubic slice, a negative discriminant at a prime power suffices for failure; for an exclusion, also retain the degree and check the signs of the real roots, for example via nonnegative gamma coefficients and positive constant term.

I have no computed minimum ratio, failing histogram, or specialized discriminant to report. These constructions leave the conjecture viable; none supplies the required polynomial and root certificate.
