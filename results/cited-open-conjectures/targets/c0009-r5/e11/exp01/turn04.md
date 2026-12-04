REPORT:

**Neither repair yields an avoiding \(K_{28}\), even when all 290 interblock edges are recolored freely.** Both proposed pairs eliminate every red alternating 9-path in the initial coloring, but they create blue cycles that cannot all be removed.

| Blue partner of \(7a\!-\!8\) | Initial counts \((F,R,C)\) | Blue cycle blocking deletion-only repair | Sharp crossing bound after freeing interblock edges |
|---|---:|---|---:|
| \(8\!-\!12\) | \((0,0,65)\) | \((1,7a,8,12)\) | 3 |
| \(9\!-\!11\) | \((0,0,78)\) | \((1,7a,8,15)\) | 5 |

Every nonfixed edge of each displayed cycle creates a red alternating 9-path if turned red. Since further blue-to-red flips preserve that path, both deletion searches fail at the root.

For the free-interblock search, the crossing bound means that **every** blue-cycle-free coloring with the prescribed block interiors has a red alternating 9-path using at most that many interblock edges. Both bounds are sharp: lowering either by one gave a satisfiable instance. The two contradictions were independently checked using clauses from actual forbidden copies: 9 cycles and 11 paths for the first pair, 118 cycles and 111 paths for the second.

This rules out the stated hypothesis, not Conjecture 4.7. The avoiding \(K_{27}\) gives \(R_{\mathrm{ref}}(P_9^{\mathrm{alt}},C_4^{\mathrm{mon}})\ge 28\); these restricted exclusions are consistent with equality but do not prove it.
