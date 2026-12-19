{
  "action": "deepen",
  "reason": "The failed moment test misses even an unbalanced complete tripartite graph. A two-parameter extension of the surviving moment bound is exact on every complete tripartite graph, balanced or not. It gives the exact normalized value 9/25 on K₉,₉,₂ and needs moments only through degree six.",
  "hypothesis": {
    "idea": "Test whether this stronger bound settles the remaining 14 ten-cell cores at unrestricted weights. Write B=A/n, ρ=λ₁(B), and dₖ=tr(Bᵏ)−ρᵏ, removing one Perron eigenvalue. Then s⁺/n² ≤ U(u,v)=tr(B²)+2u d₃+(u²+2v)d₄+2uv d₅+v²d₆ for all u,v≥0. Test whether min U≤4/9 wherever the deletion certificates fail.",
    "why": "For each remaining eigenvalue x, x²(1+ux+vx²)² majorizes max(x,0)². If the two negative eigenvalues of a normalized complete tripartite graph are −a and −b, choosing 1+ux+vx²=(1+x/a)(1+x/b) kills both exactly. Setting v=0 recovers the earlier one-parameter bound, so the optimized test cannot be weaker.",
    "compute": "Minimize the convex quadratic in u,v at each trial weight, then search for weights maximizing that minimum. Start with ≥4 distinct weights and max/min>4 on the 14 cores. Certify passing regions using fixed rational u,v and a rational lower bound on ρ: substituting that lower bound in each dₖ only increases U. If min U exceeds 4/9, test the actual positive spectrum there; report a counterexample only with integer weights, exact clique number, and a certified strict spectral crossing."
  }
}
