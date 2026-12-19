REPORT:
No counterexample: the maximum is **128 four-word cosets, or 512 words**, for the proposed placement and every relocation tested. A counterexample needs 129 cosets.

For \(D=C_1\cup C_5\cup\{0,8,2\}\), enumerating the submasks of all 24 translates gave \(|E|=9{,}109\). Exactly 649 cosets \(x+V\) had all four words in \(E\). Their compatibility graph had 50,421 edges.

**Exact upper certificate.** Assign the following hexadecimal columns to coordinates \(0,\ldots,23\), in order, and color a word by the XOR of its selected columns:

`40 22 00 36 29 3b 00 3a  40 2a 00 2a 0c 37 00 3f  40 32 00 39 2d 34 00 0e`

The color is constant on each \(V\)-coset because coordinates \(0,8,16\) all have column `40`. Among the 649 good cosets, **only \(V\) had color zero**. Distinct adjacent cosets therefore have distinct colors: their XOR is a nonzero good coset. The seven-bit colors bound every clique by 128. This is sharp: \(D-1\) contains \(C_0\), so its 512 submasks form 128 compatible cosets. Taking complements gives 512 sets whose every intersection contains \(B-1\), attaining density \(2^{-15}\).

Across all 315 placements with the double fixed at \(\{0,8\}\), the original column screen covered 36 placements in 10 affine classes. All remaining 50 classes had verified 128-color certificates and matching 128-coset cliques. Thus the four-word parity-coset hypothesis is ruled out for this entire placement family; the unrestricted conjecture is not settled by this test.
