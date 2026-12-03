[
  {
    "idea": "Audit the proposed proof of (1), using the Ringel–U₂,₄ oriented 2-sum to isolate the incomparable-flat step.",
    "why": "The evidence favors (2). This audit has the highest payoff: if the recursion is valid, Corollary 7.1 settles every normal-crossing case without further sampling.",
    "compute": "Check the largest-e-zero-face multiplicity against Hochstättler–Welker’s primary statement, keeping its halving distinct from the halving at b_g=0. Then verify that lifted local Gram projections use only earlier strata, kill pairings with incomparable strata, and cancel finite-flat factors even when the finite flat is not flat in M/g. For an exact diagnostic, 2-sum Ringel at 9 with the four columns (1,0),(1,1),(1,2),(1,3) at the first column. Dualize the full positive lexicographic extension of the dual, Ringel labels first. For the surviving sides S,T and empty-flat stratum O, test V_ST−V_SO V_OO⁻¹V_OT=0 at b_i=1/(i+1), indexing from 1.",
    "progress_signal": "A complete symbolic audit proves (2). A nonzero residual challenges only the proof; for a counterexample, compare the 133-by-133 common-face determinant at q=3 with [11]₉^42[3]₉^35[8]₉^6."
  },
  {
    "idea": "Transfer the determinant from straight lines to all normal-crossing affine pseudoline arrangements by matching only their unbounded tope signs.",
    "why": "This could exclude an entire dimension from the search. It does not require stretching the bounded pseudoline arrangement.",
    "compute": "Use maximal infinity faces to show that the labeled unbounded sign set U is determined by the cyclic order of directions and the affine order within each parallel class. Choose rational normals in that order and rational offsets respecting each class order while avoiding triple concurrence. As a diagnostic, decone Ringel at 1 and add [2+,1+], [2+,1−], [4+,1+] successively. Compare the 22 unbounded sign words with those of the straight-line model, not just their counts.",
    "progress_signal": "Identical U gives identical V_U entrywise. Showing that normal crossing also fixes the underlying homogenized matroid gives equal full Varchenko determinants; Jacobi and the normal-crossing inverse identity then transfer (2). The explicit Ringel face-matrix target is [11]_t^6[8]_t^2[9]_t, t=q²."
  },
  {
    "idea": "Test every generic lift of the positive non-Pappus resolution with one 90-row separation matrix.",
    "why": "This subsumes the individual circuit-wall mutations and goes beyond the logged q=2 checks. It needs neither a connected mutation graph nor an assumption that all circuit-sign selections are valid lifts.",
    "compute": "Resolve χ(X,Y,Z) to + in the supplied Pappus configuration. Start with its 58 direction topes. For each of the eight circuit lines L, append both circuit signs on L combined with both outside directions of N/L. Over Q(q), project off the direction topes; each candidate projection can first be computed on the six direction words matching it outside L. Check orthogonality to all 58 words, zero residual pairings between distinct lines, and the two-direction block ((1−t)^3/(1−t^3))[[1,q^6],[q^6,1]] for each fixed circuit sign, t=q².",
    "progress_signal": "If the blocks pass and the infinity partition selects one circuit sign per line, the central determinant, Jacobi and the inverse identity give [9]_t^13[6]_t^8 for every genuine lift. A failed block needs a valid explicit lift and an unequal common-face determinant before it counts."
  },
  {
    "idea": "Use the realizable Pappus degeneration as a control for two small nonrealizable dual lifts.",
    "why": "This is the cheapest full-polynomial comparison: relaxation changes the underlying matroid by one basis, and the bounded matrices have orders only 19 and 20.",
    "compute": "Let P₀ be the supplied rational Pappus configuration and P₊,P₋ its two resolutions of XYZ. Extend each P by g along the full positive list A,B,C,D,E,F,X,Y,Z, then dualize. Compute D₊ and D₋ directly from distinct common feasible faces. With t=q², the proven control is D₀=[9]_t^12[3]_t^9; test D₊=D₋=(1+t³+t⁶)D₀, starting at q=2 where the multiplier is 4161.",
    "progress_signal": "One unequal value against the control gives a counterexample for the corresponding resolution. Agreement at q=0,…,120 certifies both identities: the determinants are even in q and have t-degree at most 6·20."
  },
  {
    "idea": "Test a missing factor cheaply with two series classes in a dual Ringel lift.",
    "why": "A disconnected restriction has zero beta invariant despite being cyclic. The resulting 28-by-28 test distinguishes the published product from one containing a spurious factor.",
    "compute": "In the supplied Ringel seed replace 1 and 2 by positive parallel classes of sizes 2 and 3. Extend by g=[1+,2+,3+] using the original representatives, then dualize. At q=2 modulo 11, form each bounded entry as (−2)^d times the sum of 3^dim G over distinct common feasible faces. The target [12]_t^21[2]_t^7[3]_t^7 is 7 modulo 11 at t=4, whereas [5]_4 vanishes.",
    "progress_signal": "Any residue other than 7 certifies failure of (2) for this explicit normal-crossing lift. A residue of 7 passes only this specialization."
  },
  {
    "idea": "Test the explicitly signed octahedral-graph extension as a nonlexicographic source of nonrealizability.",
    "why": "Unlike the logged K₆ experiment, this construction specifies every cut sign. The obstruction lies in the extension itself, not in an already nonrealizable direction minor.",
    "compute": "Orient K₂,₂,₂ with parts {1,4},{2,3},{5,6} by increasing labels. Assign each oriented bond S the sign of its sum under (1,4,4,1,−5,−5); resolve 125,345 positively and 135,245 negatively, with opposite signs on complements. Verify the corank-two localization axioms before dualizing at g. Check nonrealizability by graphic projective uniqueness and the incompatible identity y(125)+y(345)=y(135)+y(245). Compare the 64-by-64 bounded face determinant with [3]_t^48[4]_t^3[5]_t^24[8]_t^18[12]_t^11.",
    "progress_signal": "Once localization and normal crossing are verified, one unequal integer evaluation suffices. Agreement at q=0,…,448 certifies this object by the t-degree bound 7·64."
  },
  {
    "idea": "Double A and B on the same non-Pappus line before lifting, to concentrate several published exponents at one root.",
    "why": "This merges the parallel-copy tests into one multiplicity-sensitive example. The enlarged ABC flat has class sizes (2,2,1) and dual Möbius invariant 4; a root-nullity test alone would not check the combined order.",
    "compute": "Add positive copies A′,B′ to the positive non-Pappus resolution. Extend its dual by the full positive list A,B,C,D,E,F,X,Y,Z,A′,B′ and dualize back. The target is [11]_t^13[9]_t^6[8]_t^3[7]_t^8[6]_t^4. Compute the 89-by-89 common-face determinant at q=3 modulo 7^11: the [9] and [6] factors together predict the residue 7^10.",
    "progress_signal": "A different residue is an exact counterexample certificate. If it agrees, q=0,…,267 suffices for a full comparison by the t-degree bound 3·89."
  },
  {
    "idea": "Force a nonempty infinity stratum to survive elimination but contribute zero final exponent.",
    "why": "This distinguishes a stratum that must be included in the Gram recursion from a factor that must disappear from the determinant. It also tests incomparable flats meeting in that stratum.",
    "compute": "In Ringel, add a positive copy p′ of p=1, a coloop u, then v=[p+,u+]. Dualize the full positive lexicographic extension of the dual in order 1,…,9,p′,u,v. For C={p,p′}, the predicted stratum has 32 topes but N/C=U₂,₈⊕U₁,₂ has beta invariant zero. Compute the 98-by-98 bounded face determinant at q=2 modulo 11. At t=4 the target [12]_t^21[8]_t^12[2]_t^77 is 4 modulo 11, while a stray [10]_t factor would vanish.",
    "progress_signal": "A residue other than 4 disproves (2) for the stated lift. Agreement rules out the stray factor at this specialization, not all possible discrepancies."
  }
]
