{
  "action": "deepen",
  "reason": "The census favors positivity through k=4, but only two mixed pairs have all-k certificates. Testing interior degrees along rational slopes can detect a failure at arbitrarily large k without imposing a cutoff or mistaking a negative q-layer for a counterexample.",
  "hypothesis": {
    "idea": "A mixed pair that passes the census may first fail at k>4 in a degree between two consecutive multiples of k.",
    "why": "On each rational slope the actual coefficient is a piecewise polynomial in one integer, so its sign can be tested exactly even on the final unbounded interval.",
    "compute": "For strictly dominated pairs of size n≤10, compute B(q,t)=[P_μ(t)]J_λ(q,t)=Σ B_ij q^i t^j. Test k=bM and d=(bh+a)M for reduced fractions 0<a/b<1 with b≤6 and 0≤h<deg_q B. Set u_i=b(h−i)+a. The exact coefficient is Σ_{u_i M≥j} B_ij binom(u_i M−j+n−1,n−1). Split at the activation thresholds; on each interval isolate the polynomial's real roots and test whether a negative region contains an integer M with bM≥5. Recompute any hit independently by (4.2) and report λ, μ, k, d and the negative integer."
  }
}
