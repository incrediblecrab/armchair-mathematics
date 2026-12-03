REPORT:

**No counterexample was certified.** For \((k,\ell)=(5,6)\), the computation establishes \(25\le R_{\mathrm{ord}}(K_5,\mathrm{AP}_6)\le26\). The conjecture predicts 26. No avoiding colouring on 25 vertices was found, but the unrestricted endpoint search did not prove UNSAT.

The lower certificate is two consecutive copies of the 12-vertex red mask `0x55295ebbc1a0570`, with every cross edge red (pairs indexed lexicographically from bit zero). Each block has no red triangle and no blue \(\mathrm{AP}_6\), so the join has **zero red \(K_5\)** among 42,504 five-sets and **zero blue \(\mathrm{AP}_6\)** among 134,596 six-sets. For the upper bound, the neighbourhood enumeration reproduced the **87-blue-edge minimum lower bound** on 25 vertices using integer-checked dual bounds. An avoiding graph on 26 vertices would have at most 94 blue edges by peeling, yet counting edges over all vertex deletions gives \(26\cdot87\le24\cdot94\), i.e. \(2262\le2256\).

The endpoint search gave three exclusions:

- **\(a=20,\ldots,24\) are impossible.** The red neighbourhood of vertex 25 has at most 18 vertices: on 19 vertices, avoiding red \(K_4\) requires at least 67 blue edges under the \(\mathrm{AP}_6\) constraints, while peeling permits only 66.
- **For \(a=19\), the prefix \(P=[18]\) has 11, 12, or 13 blue \(\mathrm{AP}_4\) starts.** Fourteen starts would force a red suffix pair to miss twelve starts in common. All 455 placements of those twelve were excluded: 454 by independently checked proofs and one by a forced blue \(K_6\). Consequently \(58\le e_{\rm blue}(P)\le47+13=60\). At 13 starts, 14 of 105 start patterns were excluded; **91 remain unresolved**.
- **The supplied near miss cannot be repaired locally.** Even with both endpoints free, checked proofs exclude every interior colouring within 11 edge changes of the seed, and every edit set confined to edges incident to any three interior vertices. Its unique blue \(\mathrm{AP}_6\) is on \((8,15,17,18,20,22)\).

The endpoint hypothesis remains plausible, but cases \(a=1,\ldots,19\) are not fully excluded. The evidence rules out local repairs of the seed; it does not distinguish 25 from 26.
