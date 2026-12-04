REPORT:

**No counterexample.** At \(n=31\), the fractional packing bound succeeded for every \(D\) with \(2\le |D|\le27\), across all **2,311,459 affine classes**, when restricted to holes with at least four witnesses. No four-shift anchor search was needed.

Packings from a single rotation orbit sufficed. Singleton packings certified 2,276,082 classes. Arithmetic progressions of at most three rotations certified another 35,342. The remaining 35 classes all had \(|D|=27\); four rotations sufficed for every one. For \(|B|=1,2,3\), separately verified binary-code coset packings gave the bound \(2^{|D|}\) even without the four-witness restriction.

**Exact noninterval example.** Take \(B=\{0,1,5,6\}\) and \(D=\mathbb Z_{31}\setminus B\). For each realized mask \(m\) of size at least four, let \(k(m)\) be the largest \(k\le4\) for which \(m,m+j,\ldots,m+(k-1)j\) are pairwise disjoint for some \(1\le j\le15\). The exact hole multiplicities, summed over all masks with \(k=1,2,3,4\), respectively, were
\[
(8{,}407{,}573,\quad46{,}405{,}140,\quad86{,}980{,}916,\quad244{,}982{,}646).
\]
Dividing each entry by its packing length and summing gives **\(731{,}096{,}659/6<2^{27}\)**. Capping the same rule at three gives \(426{,}793{,}991/3>2^{27}\): the fourth rotation changes the verdict for this certificate.

To replay the certificate, start with weight one on the full shift mask. For each \(h\in D\), split every entry \((m,w)\) into \((m,w)\) and \((m\cap(h-D),w)\), merging equal masks and discarding those of size below four. This enumerates holes contained in \(D\), so the final weight of each mask containing shift zero is its exact multiplicity \(w\). In each orbit \(O\), take the least integer mask containing zero and the least step attaining \(k\). Give that packing rational weight \(|O|w/k\). Averaging over its rotations is valid even for an asymmetric family: at most one of the disjoint masks can be selected.

The hypothesis therefore works for the entire four-witness regime at \(n=31\). This is evidence for the conjectured density, not a proof for arbitrary \(n\) or an independent verification of the smaller-mask searches in the research log.
