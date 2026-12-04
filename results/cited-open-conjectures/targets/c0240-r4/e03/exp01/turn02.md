REPORT:

Every six-point complement \(D\subseteq\mathbb Z/n\mathbb Z\) for \(12\le n\le23\) has maximum compatible hole-family size **exactly 64**. The computation covered all 345,312 choices of \(D\) in 1,664 affine classes, including all 44 classes at \(n=14\) and all 245 at \(n=21\). Every class admitted a verified binary matrix certificate; none required clique search.

For each representative, the computation assigned six-bit columns \(c_i\) to the residues and checked that, on every translate \(D+t\), the 64 subset XORs were all distinct. If holes \(X,Y\) are compatible, then \(X\cup Y\subseteq D+t\) for some \(t\). Thus distinct compatible holes have distinct XORs, so a compatible family has at most 64 members. All 64 subsets of \(D\) are mutually compatible, attaining the bound.

For an explicit certificate at \(n=14\), take \(D=\{0,1,2,3,4,6\}\) and columns, in residue order, `(1, 2, 4, 8, 16, 45, 32, 52, 46, 10, 24, 22, 49, 27)`. Each of the 14 translates gives every XOR from 0 through 63 exactly once.

The finite hypothesis is confirmed: the maximum density throughout this range is \(64/2^n=2^{-|B|}\). No counterexample exists among these parameters; the general conjecture is not settled by this computation.
