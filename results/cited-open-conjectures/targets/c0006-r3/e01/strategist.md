[
  {
    "idea": "Test (k, ell) = (3, 33) at the conjectured threshold N = 80 by reordering a fixed triangle-free red graph.",
    "why": "Use ten vertices of each type in Z/8, with an edge red exactly when the type difference is 1, 4, or 7 modulo 8. No two allowed differences sum to an allowed difference, so there is no red triangle in any order. The largest blue clique has only 30 vertices: the type graph has independence number 3. The remaining question is whether the order can keep every blue alternating path below 33.",
    "compute": "Enumerate permutations p of the eight types with p[1] = 0, which loses nothing by translation. Place a copies of each type in order p, then 10-a copies in order t+s*p modulo 8, for a in {3,5,7}, t in Z/8 and s in {-1,1}. This gives 241,920 words. For each, compute the longest blue alternating path by interval DP: from a blue starting pair i,j, alternately move the left and right endpoints strictly inward along blue edges. Row and column maxima give O(N²) time per word.",
    "progress_signal": "Save the minimizing word and its exact maximum when the path starts at the left endpoint. A maximum of at most 32 certifies R_ord(MC_3, AP_33) >= 81; a larger minimum excludes only this family of orders."
  },
  {
    "idea": "For ell = 4, look for a repair confined to the two ends of the order at (k, N) = (8, 23) and (9, 26).",
    "why": "Start with ij blue exactly when j-i is 1 or 2. A blue AP_4 is impossible because its three edge spans strictly decrease. At N = 3k-1, a red MC_k needs k-1 forward gaps of at least 3, leaving at most one unit of slack. Thus every red cycle closes on one of just three edges: (1,N-1), (2,N), or (1,N). Recolouring near the ends could break these cycles without introducing a blue AP_4.",
    "compute": "Free every edge whose endpoints both belong to the union of the first five and last five vertices; keep all other edges fixed. Solve the resulting 45-variable SAT instance using the forbidden ordered k-tuples and 4-tuples. Leave the three closing edges free rather than assuming all must turn blue.",
    "progress_signal": "For a satisfying assignment, publish the flips from the initial colouring and independently enumerate all increasing k-tuples and 4-tuples. Zero red cycles and zero blue paths at N = 3k-1 disprove the conjecture. UNSAT rules out only this repair region."
  },
  {
    "idea": "Test whether the ceiling is one vertex too high at (k, ell) = (5, 6) or (4, 8), using an unrestricted upper-bound search.",
    "why": "For even ell the ceiling adds a half-unit, and the paper gives no general construction attaining the predicted lower bound. Unlike a failed construction search, a refutation of all avoiding colourings one vertex below the prediction would settle the instance.",
    "compute": "Test N = 22 and 24 respectively, one 300-second proof-logging SAT run each. With one Boolean per edge meaning red, add a negative clause on the consecutive and closing edges of every increasing k-tuple. Add a positive clause on the zigzag edges of every increasing ell-tuple, starting at its smallest vertex. Impose no symmetry restrictions.",
    "progress_signal": "An independently checked UNSAT proof certifies R_ord <= 22 or <= 24, below the respective predictions 23 and 25. A verified SAT colouring instead establishes the conjectured lower bound for that pair; a timeout establishes neither."
  }
]
