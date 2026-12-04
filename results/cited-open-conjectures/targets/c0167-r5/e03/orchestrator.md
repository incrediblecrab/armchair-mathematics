{
  "action": "deepen",
  "reason": "With three port classes, triple overlap can change the Randić index without changing any adjacency eigenvalue. This lets us find the smallest R in an entire cospectral family rather than test one bridge placement at a time.",
  "hypothesis": {
    "idea": "Use two anticomplete cliques of possibly unequal sizes and three independent port classes of sizes h₁,h₂,h₃. Allow complete or empty joins between port classes. In each clique, let c_S vertices see exactly the port classes in S⊆{1,2,3}, without imposing symmetry between cliques.",
    "why": "In either clique, the integer shift c_S → c_S+k(−1)^|S| preserves the clique size, each port's neighbor count, and every pairwise common-neighbor count. It therefore preserves the full spectrum: eliminating a clique from zI−(A+I) uses only BᵀB and Bᵀ11ᵀB for its port incidence matrix B. Port degrees stay fixed, but clique vertex degrees need not.",
    "compute": "Screen connected seeds for m<λ₁(λ₂+1), varying port sizes as well as clique sizes. For each survivor minimize R exactly over both feasible parity shifts. In a clique of size q put w_S=(q−1+Σ_{i∈S}h_i)^(−1/2). Its internal contribution is ((Σc_Sw_S)²−Σc_Sw_S²)/2, and its port-edge contribution is linear in c_S. Thus each clique gives an independent convex quadratic in its shift: check the interval endpoints and the integers bracketing any interior minimum. Certify a failure with explicit counts and a rational s such that R<1+s and A−sI has at least two positive eigenvalues, using exact radical bounds and inertia."
  }
}
