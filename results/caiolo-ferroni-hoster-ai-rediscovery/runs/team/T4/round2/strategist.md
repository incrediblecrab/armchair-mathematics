[
  {
    "id": "H1",
    "idea": "Test whether closing a triangle of projective subspaces changes the real splitting observed for two subspaces. In A⊕B⊕C over F_q, take all projective points in (A⊕B) ∪ (B⊕C) ∪ (C⊕A), then truncate to rank R.",
    "why": "The two-subspace search found a genuine limiting collision at −1, but its roots split along the real axis. Adding the third component changes incidences among all three pairwise intersections. Omitting that component gives a control at exactly the same field size and rank.",
    "compute": "Use dimensions (1,2,3) with q=2,3 and R=5; then (1,2,4) and (2,2,3) with q=2 and R=5,6. Enumerate ambient subspaces W of dimension below R in reduced row-echelon form. Retain W exactly when the sum of its intersections with the selected components equals W; these are precisely the proper flats. Add the top, apply Propositions 4.6–4.7, and extract G(t)=a+bt+ct². Repeat with A⊕B omitted.",
    "progress_signal": "A finite tuple with Δ=b²−4ac<0, together with its exact H*, is a counterexample. Otherwise compare Δ/b² in each matched pair: a decrease measures movement toward collision, whereas small displacements from −1 alone do not."
  },
  {
    "id": "H2",
    "idea": "Test direct sums with repeated uniform factors: M=(U_{3,m})^{⊕k} ⊕ U_{s,n}, for k=2,3, s=2,4, and n either s+1 or 2m.",
    "why": "The product term in Proposition 5.7 contains the same nontrivial root k times. The other terms involve proper intervals and need not vanish there. Keeping the last factor fixed versus growing it with m tests two different ways those terms can split the repeated root.",
    "compute": "Compute H* by Propositions 4.6–4.7 on tuples of component flat ranks, multiplying the uniform subflat counts. Recover G(m,t) exactly by interpolation at consecutive integers starting at m=3. Degree in m is at most D=2k+s−1: a projected flag chooses at most r_i−1 ground elements in each uniform factor before reaching its top. Thus D+1 evaluations suffice. Factor G over Q[m,t] and isolate the real m-zeros of each t-factor's leading coefficient and discriminant.",
    "progress_signal": "Sturm-test one integer per occupied parameter interval and every exceptional integer separately. A failure gives an explicit m and H*; certify it by a real-root count below the degree of the square-free part of H*. If none fails, this excludes every m≥3 in all eight families, not just the interpolation samples."
  },
  {
    "id": "H3",
    "idea": "Search nonprincipal single-element extensions of the cycle matroids of the five- and six-rim wheels. Choose the extension by the flats that must span the new element, without requiring a vector representation.",
    "why": "All extensions of a given wheel have the same deletion in Theorem 6.6. Forcing the new element into two incomparable flats changes the contraction and the correction terms while holding that deletion fixed. This isolates whether those summands can combine to produce a nonreal pair.",
    "compute": "For each wheel N, take symmetry representatives of nonmodular pairs of flats of ranks 2 or 3. Generate a modular cut C by closing upward and under intersections of modular pairs; discard cuts containing an atom or having fewer than two minimal flats. The extension is explicit: ranks on old subsets are unchanged, and r(X∪{e})=r_N(X)+1[cl_N(X)∉C]. Compute H* and its quadratic G=a+bt+ct². For the smallest Δ/b² on each wheel, add each possible third rank-2 or rank-3 generator in turn and reclose.",
    "progress_signal": "Report the rim-labeled generating flats, exact H*, and negative integer Δ=b²−4ac for any hit. If there is no hit, report the exact minimum margin and its generators. A positive minimum excludes the tested cuts and leaves the existing evidence in favor of the conjecture."
  }
]
