REPORT:

**All five patterns have exact maximum \(2048\), hence density \(2048/2^{15}=1/16=2^{-|B|}\).** None admits a family of size \(2049\).

For each \(c\), the computation enumerated all \(32^3\) subsets \(S\) and recorded the mask \(Q(S)\) of translates contained in \(S\). For \(c=0,1,3,4\), there were \(1829\) distinct nonempty masks and \(15714\) subsets with empty mask. For \(c=2\), those counts were \(1914\) and \(15704\). This difference did not change the maximum.

**Reproducible upper certificate:** In \(\mathbb F_2[\alpha]/(\alpha^4+\alpha+1)\), label position \((i,h)\) by \(\alpha^{ki+3h}\), taking \(k=5\) for \(c=2\) and \(k=10\) otherwise. Evaluate each of the 16 binary linear functionals on the 15 labels to obtain a code \(C\). On each of the 15 translates of \(B\), the restrictions of the codewords took all 16 four-bit values exactly once. Thus two distinct subsets in the same XOR coset of \(C\) differ somewhere on **every** translate: their intersection contains none. The computation also checked this directly by verifying that the 16 placement masks in each coset were pairwise disjoint.

A valid family therefore takes at most one subset from each of \(2^{15}/16=2048\) cosets. All \(2048\) supersets of the untranslated \(B\) attain the bound, since every pair contains that same \(B\) in its intersection. This rules out the proposed counterexample for every tested \(c\), without settling the general conjecture.
