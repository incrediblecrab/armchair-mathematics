{
  "action": "deepen",
  "reason": "A pole at a root of unity can rule out infinitely many spider pairs with one polynomial computation. It also gives a precise filter for where to look for a counterexample, rather than just extending the exhaustive search by one order.",
  "hypothesis": {
    "idea": "For two nonisomorphic spiders of the same order and leaf count, let l be the smallest arm length whose multiplicity differs, k=l+1, and r=n−k. Equality requires the path numerator N_k(q)=D_k(q) ps(X_{P_k}) to be divisible by the cyclotomic polynomial Φ_r(q).",
    "why": "The unmatched arms have the same count and total length on both sides, so r>k and r exceeds every arm length. Thus every connected r-vertex set contains the hub, and deleting its complement removes arm suffixes totaling k. Suffix choices using only lengths below k contribute identically: they see the same arm lengths below l and the same number of arms reaching l. The only discrepancy comes from removing one entire k-vertex suffix, whose complement contribution is ps(X_{P_k}). Hence at a primitive r-th root ζ, (1−q^r)(S_T−S_T′) evaluates to (−1)^(r−1) times the nonzero difference in counts of arms reaching k, times ps(X_{P_k})(ζ).",
    "compute": "Verify the residue identity directly on small spiders, then compute N_k exactly through k=64 using F_0=1, F_k=Σ_{j=1}^k (−1)^(j−1)F_{k−j}/(1−q^j), and N_k=D_k F_k. Extract all cyclotomic factors Φ_r with r>k. An empty list for a given k excludes every spider pair with that first differing length, regardless of order. For each surviving (k,r), search only order n=k+r; a cyclotomic zero alone is not a collision. Verify any surviving pair by distinct sorted arm lists and equal full integer numerators D_n S_T."
  }
}
