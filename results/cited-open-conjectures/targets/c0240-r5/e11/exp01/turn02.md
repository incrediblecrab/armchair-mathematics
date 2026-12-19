REPORT:

**No counterexample exists at \(n=37\).** All 13,344 affine/complement classes with \(H>2/3\) admitted binary basis certificates without imposing shift symmetry. Together with the mean bound for \(H\le 2/3\), this gives \(M_{37}(B)=2^{37-|B|}\) for every \(B\subseteq\mathbb Z/37\). This confirms the tested hypothesis, not the conjecture for arbitrary moduli.

**Enumeration.** If every nonzero shift adds at least six points, then \(H\le 36/64<2/3\). Otherwise, scaling a shift that adds at most five points to \(1\) gives a representative with at most five cyclic runs. Before affine deduplication, the translation-class counts matched \(\binom{k-1}{j-1}\binom{36-k}{j-1}/j\) at every tested \((k,j)\). The totals for \(j=1,\ldots,5\) were \(18,\ 1{,}785,\ 62{,}832,\ 1{,}043{,}460,\ 9{,}414{,}328\). Of 51,598,744 nontrivial affine/complement classes, 51,585,400 passed the mean bound. The survivors were concentrated at \(|B|=7\): 7,753 classes, compared with 1,504 at size 8 and 398 at size 9.

**Certificate checks.** Independent binary elimination verified all 493,728 translate ranks for the survivors and all 493,728 complementary ranks. Full rank on every translate means two distinct strings in one row-space coset differ somewhere on *every* translate, so their intersection cannot contain one. A valid family therefore takes at most one string per coset, giving the star bound. No class remained for signature splitting.

**Rebuildable example.** Take \(B=\{0,1,\ldots,14,16,18,21\}\), with \(H=11011/16384>2/3\). Assign the columns on \(B\), in increasing residue order, the integers \(2^0,\ldots,2^{17}\), read as binary vectors. Assign the remaining residues, also in increasing order, these columns:
```text
64655 196934 68372 178295 148429 180325 56308 251231 12764 3724
37973 244652 41665 187468 78010 39611 48511 172013 188929
```
Every one of the 37 translates has rank 18. The resulting upper bound is \(2^{19}=524{,}288\), attained by the family of all supersets of \(B\).
