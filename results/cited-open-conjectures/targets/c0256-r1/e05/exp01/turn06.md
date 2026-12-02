REPORT:

The odd-step graph hypothesis is **false**, but its common-mask test rules out a counterexample at \(N=512\). The weight-161 graph has clique number **22**, yet no single weight-161 mask supports even **17** odd unsigned steps. Combined with the earlier exclusions, this gives maximum **320** in \(\mathbb Z_{512}\). It does not settle the conjecture for larger powers of two.

The graph has 64 vertices and 1,696 edges. An explicit maximum clique is
\[
\{1,5,7,9,13,17,19,23,29,53,61,67,75,99,105,109,111,115,119,121,123,127\}.
\]
Up to sign and inversion, the only forbidden pair ratios are \(3,25,37,43,87\). Every other ratio has a witness obtained by dilating a periodic interval of width \(\lceil161m/256\rceil\) modulo \(m\in\{32,64,128,256\}\), then thinning to weight 161.

**Four common-mask obstructions suffice.** No weight-161 mask simultaneously avoids all cyclic three-term progressions at the steps of any one of
\[
(1,11,15),\quad(1,5,9),\quad(1,5,27),\quad(1,15,19).
\]
An independent exhaustive prefix search rejected these triples in 138, 36, 342 and 817 nodes, respectively. Forbidding every odd-unit dilate of these four triples, with steps reduced modulo sign, lowers the maximum allowed clique size from 22 to **16**. This last number is an upper bound on jointly active steps, not a claim that one mask realizes 16. Odd counts \(161,162,163\) each require at least 17; thinning preserves activity, so all three are excluded.

For odd counts \(164,165,166\), the verified distance upper bounds were respectively \(15060,13205,10920\), strictly below the required exact sums \(15088,15015,14940\). This excludes the remaining three cases. The residues \(1,3,4,5,7\bmod 8\) attain 320 with no projective 3-cube; the 22-clique refutes only the graph hypothesis, not the paper’s conjectured bound.
