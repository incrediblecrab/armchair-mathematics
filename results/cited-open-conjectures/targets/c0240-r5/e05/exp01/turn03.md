REPORT:

No counterexample exists with at most seven distinct witnesses for \(n=25,27,29\). For every \(B\) at each of these moduli and every nonempty cluster \(W\) of at most seven translates, the exact maximum is \(2^{n-|B|}\): a star on any witness in \(W\) attains it. All three searches were exhausted; there were no timeouts.

| \(n\) | Classes with a pair at distance \(1\)–\(3\), up to affine symmetry and complement | Ruled out by six-term bound | Verified binary-basis certificate | Unresolved |
|---:|---:|---:|---:|---:|
| 25 | 3,874 | 3,125 | 749 | 0 |
| 27 | 8,294 | 6,916 | 1,378 | 0 |
| 29 | 7,816 | 6,889 | 927 | 0 |

The six-term bound uses \(L_6\), the sum of the six largest \(2^{-|C\setminus B|}\) over distinct translates \(C\ne B\), or all terms if fewer exist. Take a member with the minimum number \(r\) of witnesses in \(W\). If \(r=1\), every member contains that witness. Otherwise every member contains one of those \(r\) witnesses and at least \(r-1\) others. Counting these ordered witness pairs gives \(|\mathcal F|/2^{n-|B|}\le rL_6/(r-1)\le 2L_6\). In particular, classes with no pair at distance \(1\)–\(3\) cannot win: their ratio for \(r\ge2\) is at most \(12/16\).

For all **3,054** classes left by the bound, binary matrices were verified to have full rank on every translate, and their duals on every complementary translate. Two distinct sets in one row-space coset therefore cannot share a witness. This proves the star bound for those classes even **without** the seven-witness restriction. The last three masks to certify were `0x318c67` at \(n=25\) and `0x124924b`, `0x124924f` at \(n=27\), with exact unrestricted maxima \(16{,}384\), \(131{,}072\), and \(65{,}536\), respectively.

The seven-witness hypothesis is dead at these three moduli. The computation does not rule out larger clusters in the bound-only classes or a counterexample at another modulus.
