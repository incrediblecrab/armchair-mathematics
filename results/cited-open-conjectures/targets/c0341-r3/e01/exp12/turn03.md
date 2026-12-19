REPORT:

**No counterexample: the tested patch chains have \(\chi_f=7/3<5/2\) for every length and every dihedral twist.** For two blocks between end caps, all eight rotation-parity triples in \(\{0,1\}^3\) gave planar graphs with 112 vertices, 154 edges, and odd girth 7.

The hypothesis did not specify block edges, so the conclusion is for this explicit realization: a cap has a rim \(r_0,\ldots,r_6\) forming \(C_7\), a port \(p_0,\ldots,p_{13}\) forming \(C_{14}\), and paths \(r_i-s_i-p_{2i}\). A block consists of two caps sharing their rim and otherwise disjoint.

**Exact certificate.** Using colors in \(\mathbb Z_7\), assign the following triples to each cap:
\[
r_i:i+\{0,2,4\},\qquad s_i:i+\{3,5,6\},\qquad p_j:4j+\{0,1,2\}.
\]
Adjacent triples are disjoint. Choosing a uniform color gives every vertex marginal \(3/7>2/5\). With bit \(j\) denoting \(p_j\), the port traces of probability \(1/7\) are the masks \(2709,4773,5289,5418,9546,10578,10836\). Every other independent trace, including the empty trace, has probability zero.

All 28 twists preserve this **full** law: for \(e=\pm1\), the port twist \(j\mapsto ej+d\) lifts to the color permutation \(c\mapsto ec+4d+1-e\pmod 7\). Thus each successive patch can be relabeled to agree exactly on its shared port, giving a \((7:3)\)-coloring at every chain length. Conversely, in any \((a:b)\)-coloring, the rim needs \(7b\) color incidences and each color supplies at most three, so \(7b\le3a\).

The twist-separation hypothesis is therefore ruled out for these blocks: every interface admits the same law, and adding blocks cannot raise \(\chi_f\). This does not decide the conjecture for other planar graphs.
