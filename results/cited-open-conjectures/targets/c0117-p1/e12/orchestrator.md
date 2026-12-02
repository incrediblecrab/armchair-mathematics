{
  "action": "deepen",
  "reason": "A sharper insertion bound could exclude every degree d≥m+1 for n≥2m−1. This would lower both the degree threshold and the cubic size cutoff without computing more permutation rows.",
  "hypothesis": {
    "idea": "For s=m−1, 1≤i≤s and j=s−i, write a=p(s,i), b=p(s,i−1), c=p(s+1,i). Prove (j+1)b≤i²a and c≤(√((j+1)a)+√b)². Together these give c−b≤(s+i+1)a, which controls the insertion endpoint u=1.",
    "why": "Delete the first row and index tableau dimensions by the remaining shape. The Young-lattice up operator U from rank j to j+1 has norm √(j+1). For a size-s shape with first row h, the hook formula bounds the fraction of tableaux whose maximum is in that row by h/s. Applied first at h=i−1 and then at h=i, this gives the componentwise bound f^(i−1,μ)≤i/(j+1)·Σ_{ν↗μ}f^(i,ν). Taking norms yields the first inequality. Branching at width i gives the second: lower-row additions contribute norm at most √((j+1)a), and first-row additions contribute norm √b.",
    "compute": "Verify the shape inequalities including tied first rows, then test both endpoints of the affine insertion contribution F. At u=1, F≥(n−s−i−1)a. At u=n−ℓ+1, F≥(ℓ−j−1)a+(n−ℓ)b−2√((j+1)ab). Since ℓ=d−i≥j+2, when ℓ<n the product (ℓ−j−1)(n−ℓ) is at least n−j−2≥j+1, so AM–GM suffices; when ℓ=n the endpoints coincide. Handle i=m separately via F=u−1. If a bound fails, check the full integer D before treating the failure as evidence against the conjecture."
  }
}
