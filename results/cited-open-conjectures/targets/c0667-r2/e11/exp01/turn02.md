REPORT:

No counterexample occurs at \(n=26\) among trees with a perfect matching and maximum degree at least four. With \(S=2^{36}\), **every tree tested has \(Sg>49{,}735{,}700\)**, whereas \(Sg(C(5,16))<4{,}194{,}304\). The unique closest tree in the tested class is a path on 16 vertices with **one leaf and two pendant paths of two edges** attached to each endpoint.

The census covered all 1,301 contracted trees. Of 5,328,896 orientations, 4,443,520 met the degree condition, giving **895,749 eligible isomorphism classes** after identifying contracted-tree automorphisms and global reversal. Floating-point singular values only proposed shifts; integer elimination on each expanded adjacency tree certified the gap bounds.

For the closest tree, the counts of eigenvalues strictly above the following shifts were:
\[
\begin{array}{c|rrrr}
S\cdot\text{shift}&152242656053&152242656057&152292391757&152292391761\\ \hline
\text{count}&2&1&1&0
\end{array}
\]
These nonintegral rational shifts cannot be adjacency eigenvalues, so \(49{,}735{,}700<Sg<49{,}735{,}708\). Every other eligible class had \(Sg>66{,}765{,}942\). For \(C(5,16)\), the counts above \((81919,81920,81921)/32768\) were \((2,1,0)\), giving \(g<1/16384\).

Together with the reported subcubic exclusion, this rules out **every order-26 tree with a perfect matching** as a counterexample. Order 26 without the matching restriction remains open.
