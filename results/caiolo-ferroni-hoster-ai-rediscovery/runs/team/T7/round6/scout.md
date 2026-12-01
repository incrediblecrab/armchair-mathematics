I know of no pre-May-2026 counterexample or theorem that settles the conjecture. **H3 has the clearest reduction: the two proposed seeds need only 12 and 76 nontrivial hyperplane choices**, respectively. That makes an exhaustive test more attractive than sampling. The reductions below do not establish a root failure; the conjecture may be true.

**H1 — Binary extensions and interlacing.** Crapo’s *Single-element extensions of matroids* (1965) describes extensions by modular cuts. Here the binary representation gives the cut directly: an old flat acquires the new point precisely when its span contains the appended column. Björner’s treatment of the minimum-atom labeling of geometric lattices (1992) explains why the term \(t+8t^2\) is protected: no new column lies in \(01236|45\), so its lower interval is unchanged, and appending labels last preserves the label of its cover to the top. This protects that term, not the full polynomial.

For the **full** polynomial, there are at most 46 cases up to an evident symmetry. Encode the eight columns by a \(4\times2\) array: the row is the omitted vertex of \(0123\), and the column is the included vertex of \(45\). Permuting rows \(1,2,3\) and swapping the two columns preserves the seed and gives 46 subset orbits. Do not use this reduction for the logged-order local terms without also transporting the order. Chudnovsky and Seymour’s compatibility criterion (2007) is relevant to the separator test: for real-rooted polynomials with positive leading coefficients, pairwise compatibility implies compatibility of the family. Failure of a **strict** separator is weaker than failure of compatibility, and neither by itself shows that the particular sum is non-real-rooted.

**H2 — Use complements of cyclic sets, not just cyclic flats.** Binary representation and deletion–contraction duality are standard in Oxley’s *Matroid Theory* (2nd ed., 2011). Bonin and de Mier’s *The lattice of cyclic flats of a matroid* (2008) supplies the structural distinction: duality reverses complementary **cyclic flats**, but does not generally reverse the whole flat lattice. For the proposed computation, the dual rank formula gives the exact lookup key
\[
\operatorname{cl}_{D}(E-S)=(E-S)\cup\{e\in S:e\text{ is a coloop of }P|S\}.
\]
Indeed, adding \(e\) on the dual side leaves rank unchanged exactly when deleting \(e\) lowers the primal rank. Thus the flats to tabulate are complements of **all coloop-free subsets** of \(P\), including those that are not flats. This also handles spanning \(S\) whose dual has loops. The \(GL(4,2)\) action permits caching by orbit, but a recurrence summed over orbit representatives must retain the number of actual upper flats in each orbit. With those multiplicities, the proposed square-free Sturm test covers the entire class.

**H3 — Crapo erections reduce to weighted set packing.** The relevant sources are Crapo’s *Erecting geometries* (1970) for the basis-partition criterion and Knuth’s *Random matroids* (1975) for constructive erection methods. Write \(T=M(K_4)\oplus U_{k,k}\), before truncation. Every circuit of \(T\) has size at most four, so every failure of flatness is witnessed by at most three elements spanning a missing edge. Truncation to rank six preserves those closures. Consequently the eligible hyperplanes are **exactly the proper flats of \(T\) of rank at least six**.

Each basis-cover constraint can now be indexed by its rank-six closure in \(T\): every candidate contains the basis if and only if it contains that closure. The graphic flats of \(K_4\) have rank counts \(1,6,7,1\); combining them with subsets of the \(k\) coloops gives:

| \(k\) | Rank-six flats (distinct cover constraints) | Proper flats of rank \(>6\) |
|---:|---:|---:|
| 5 | 51 | 12 |
| 6 | 162 | 76 |

Start with every rank-six flat selected. Choosing a larger flat \(H\) replaces exactly the rank-six flats inside it. Two larger choices are compatible **if and only if** they share no rank-six flat; every such packing completes uniquely by retaining the uncovered rank-six flats. At either rational cut, the packing weight of \(H\) is therefore its flag contribution minus the contributions it replaces. This optimizes over all erections of the seed, not merely the free erection, and every integral packing yields the explicit hyperplane list needed to check its cubic.
