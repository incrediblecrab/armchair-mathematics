REPORT:
**No counterexample exists for \(1\le n\le16\).** For every \(B\subseteq\mathbb Z/n\mathbb Z\) in this range, the exact maximum density is \(2^{-|B|}\). The SAT search found a matrix for all 887 classes under affine equivalence and complementation. Exact binary rank checks on every translate, for both the matrix and its dual, certified all 131,070 choices of \((n,B)\).

The certificate bounds **unrestricted** families. Write \(k=|B|\). Since the columns on every \(B+t\) have rank \(k\), every nonzero row-space word is nonzero somewhere on every \(B+t\). Two distinct sets in the same row-space coset therefore differ somewhere on each translate, so their intersection contains none. A valid family takes at most one set from each of the \(2^{n-k}\) cosets. All \(2^{n-k}\) sets containing \(B\) attain the bound.

For an explicit certificate, take \(n=16\) and \(B=\{0,2,4,5,7,8,10,12\}\). In residue order, the matrix columns are `1,145,2,50,4,8,111,16,32,245,64,92,128,107,224,176`, with bit \(i\) giving row \(i\). All 16 translated restrictions had binary rank 8, giving exact maximum size 256 and density \(1/256\).

The matrix hypothesis succeeded in every tested class, leaving no infeasible case for the clique search. This supports the conjecture but does not settle it for \(n>16\).
