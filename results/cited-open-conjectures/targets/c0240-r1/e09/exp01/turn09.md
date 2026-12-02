REPORT:

**No counterexample. The computation supports the hypothesis: for every nine-point complement \(D=\mathbb Z_n\setminus B\), the maximum is exactly \(512\), giving density \(512/2^n=2^{-|B|}\).** This settles the tested complement size, not the general conjecture.

The search covered arbitrary cyclic orders, not just orders up to a cutoff. For each run template, retain the source three-term equalities with their integer winding numbers and maximize the minimum circular gap between labeled points. The source gives a positive feasible gap, so an optimal vertex still has nine distinct points. Subtracting one tight gap equation from the others leaves integer pair-sum relations; a full-rank determinant then bounds the vertex denominator. The resulting order bounds were \(24,63,162\) for one, two, and three runs. This permits extra equalities in the image but loses none needed to transfer a compatible family.

| Cases tested | Exact result |
|---|---|
| Small images, orders \(9\)–\(24\) | All 5,217 affine classes with a nonzero-shift overlap of at least six had binary matrix certificates; all 113,781 translate ranks were checked. |
| Two-run models above order \(24\) | 6,099 transferred to certified small hosts; 1,780 were excluded by anchored neighborhood counts. |
| Three-run models above order \(24\) | Of 22,369,630 collision-free labeled models, 22,368,860 were excluded directly. All remaining 770, in seven labeled pair-sum signatures, transferred to order \(10\). |
| Templates containing a full step-cycle | No unresolved case with at most four occupied step-cosets. The only larger shapes reduced by fiber parity to the exact bounds \(64\cdot8\), \(32\cdot16\), and \(32\cdot4^2\), all \(512\). |

**Rebuildable certificate for a surviving model.** In \(\mathbb Z_{25}\), take \(D=(0,5,10,15,20,1,6,11,16)\). Map these points, in order, to \((0,2,4,6,8,1,3,5,7)\) in \(\mathbb Z_{10}\). Among the 165 unordered triples with repetition, there are 690 equal-sum pairs of distinct triples; every equality is preserved. Use binary columns
\[
(1,2,4,8,16,32,64,128,256,511)
\]
in residue order. Any nine are independent: the first nine are the standard basis and the last is their XOR. After anchoring, the induced difference map therefore gives distinct XOR values to distinct compatible omissions, since their union maps injectively into one translate. There are only \(512\) values.

Together with the supplied bound for distinct-host overlaps at most five, this leaves no nine-point case open. The bound is attained even with any prescribed admissible anchor: choose a host \(H\) containing it and take all \(512\) subsets of \(H\) as omissions. The same \(H\) witnesses every pair, including self-pairs.
