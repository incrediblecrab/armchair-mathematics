REPORT:

**The prescribed fibre search is exhausted: every binary labelling of the \(11,8,8,7\) terms over \(00,01,10,11\) has \(N_{18}\ge 7\).** Thus no choice of the three projected bits or the final lift bit gives a counterexample.

Let \(\Sigma_6(X)\) be the set of XORs of six indexed binary labels in fibre \(X\). Two exact computations give the certificate:

1. In the 11-term fibre, the minimum indexed count of zero six-sums was \(462,210,84,28,7\) at affine ranks \(0,1,2,3,4\), respectively. To reproduce this, translate one label to zero, send a basis of differences to the first \(r\) coordinate vectors, and enumerate every multiset of the remaining \(10-r\) labels in their span. Translation preserves all six-sums.
2. For each of the \(\binom{23}{8}=490{,}314\) eight-term multisets \(X=(x_i)\), compute \(\Sigma_6(X)=\{\sigma(X)\mathbin\oplus x_i\mathbin\oplus x_j:i<j\}\). Exactly \(363{,}204\) contained zero. Among those omitting zero, \(84{,}030\), \(41{,}160\), and \(1{,}920\) contained respectively \(1\), \(4\), and \(8\) punctured linear hyperplanes \(H\setminus\{0\}\). None contained zero punctured hyperplanes.

It follows that two of the \(8,8,7\) fibres have a common six-sum. If both eight-term sumsets contain zero, they intersect there. If both omit zero, their punctured hyperplanes intersect. Otherwise their union contains a whole hyperplane \(H\). The seven complementary six-sums of the seven-term fibre XOR to zero, since each label occurs six times; they cannot all lie outside \(H\), since their images in the binary quotient would XOR to one.

Choose six terms from each of the intersecting pair with the same XOR, then append any zero six-sum from the 11-term fibre. The binary sums cancel, and six copies of each selected ternary point sum to zero. The first computation gives at least seven distinct indexed witnesses. This rules out the proposed fibre sizes, not the general conjecture.
