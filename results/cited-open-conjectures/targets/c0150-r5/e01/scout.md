**I know of no certified counterexample to Conjecture 2.11. The proposed 35-vertex pair can be ruled out exactly:** its two stable specializations have different coefficients of \(q^{10}\).

For \(\alpha\) and \(\beta\), respectively, the numbers of leaves attached to the seven successive spine vertices are
\[
(2,3,2,6,6,6,3),\qquad (3,2,3,6,6,6,2).
\]
Each spine vertex together with its leaves contributes weight at least \(1\), with equality only if the spine color is \(1\) and all its leaves are \(0\). Such vertices cannot be consecutive. To attain total weight \(10\), four groups must therefore have weight \(1\) and three must have weight \(2\). The unique four nonconsecutive positions are \(1,3,5,7\). At each even position one can use spine color \(2\) with all leaves \(0\); the only alternative is spine color \(0\) with exactly two leaves, both colored \(1\). The first tree has no such even position; the second has one. Thus, directly from the coloring definition,
\[
[q^{10}]\operatorname{ps}(X_{T_\alpha})=1,\qquad
[q^{10}]\operatorname{ps}(X_{T_\beta})=2.
\]

Three literature leads apply to the searches:

1. **Exhaustive enumeration.** Wright, Richmond, Odlyzko and McKay’s *Constant time generation of free trees* gives an independent enumeration method. The expected unlabeled-tree counts at orders \(18,19,20\) are \(123{,}867\), \(317{,}955\), and \(823{,}065\). For exact verification of a modular tie, Stanley’s acyclic-orientation and \(P\)-partition method gives an independent computation of \(D_n\operatorname{ps}(X_T)\): orient edges from lower to higher color and enumerate strict order-preserving maps for each orientation. A simpler exact option is to compare stable coefficients through degree \(\binom n2\), using the stated numerator bound. For coefficient \(q^i\), colors \(0,\ldots,i\) suffice; this does **not** assume equality of any whole finite-color specialization.

2. **Branch exchange.** Schwenk’s *Almost all trees are cospectral* is a precedent for interchangeable rooted limbs, but its identities concern adjacency spectra, not coloring sums. A closer source of candidate pairs is Aliste-Prieto, de Mier and Zamora’s work on trees with the same restricted \(U\)-polynomial and the Prouhet–Tarry–Escott problem. Their constructions match component-size data for cuts of bounded size. That makes them useful candidates, not certificates: the remaining cuts still enter the stable specialization. I do not know a published limb identity that forces the proposed determinant to vanish for nonisomorphic outputs.

3. **Caterpillar compositions.** Billera, Thomas and van Willigenburg’s work on decomposable compositions and equality of ribbon Schur functions explains the proposed family precisely: \(\alpha=(a,b)\circ v\) and \(\beta=(a,b)\circ\operatorname{rev}(v)\) differ by reversal of a composition factor, which preserves the multiset of coarsenings recorded as partitions. This supplies systematic pairs agreeing when all leaf edges are retained. Aliste-Prieto and Zamora’s *Proper caterpillars are distinguished by their chromatic symmetric function* concerns the **full** function, so it does not settle stable specialization. The weight-\(10\) calculation shows why low stable coefficients are worth testing first even when the coarsening data agree exactly.
