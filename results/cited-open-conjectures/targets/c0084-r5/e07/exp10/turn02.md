REPORT:

No counterexample occurs in the specified affine \(A_7\) family. Of the 125 triples \((p,r,s)\in[-2,2]^3\), exactly 53 satisfy \(X\le w\). All 53 also satisfy \(X<Z\le w\), and **all 53 already have \(q_w(X)>0\)**. Thus the assertion holds at the base in every comparable case; no neighbor check is needed.

The minimum base defect is \(1\), attained only at \((1,-1,-2)\) and \((-1,1,2)\). For the first triple,
\[
X=(10,9,12,11,-2,-3,0,-1),\qquad
w=(-2,-3,-9,-24,18,17,27,12).
\]
Here \(\ell(X)=36\), \(\ell(w)=66\), and the degrees at \(X,s_2X,s_6X,Z\) are all \(67\). Across the 53 cases, the defect at \(Z\) equaled the base defect in 43, increased by one in six, and decreased in four.

Degrees were counted by enumerating periodic left value swaps \(t_{a,b}\) and testing \(t_{a,b}v\le w\) by reduced-word descent stripping. The cutoff \(b-a\le 2\ell(w)\) is exhaustive: both \(v\) and \(t_{a,b}v\), when below \(w\), move each integer by at most \(\ell(w)\); at \(i=v^{-1}(a)\) their values differ by \(b-a\). This rules out the proposed doubling construction on the full parameter grid, not a counterexample elsewhere.
