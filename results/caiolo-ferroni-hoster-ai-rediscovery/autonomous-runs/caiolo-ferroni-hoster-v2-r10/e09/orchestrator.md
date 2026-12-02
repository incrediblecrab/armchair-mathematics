{
  "action": "deepen",
  "reason": "The projective direct-product tests do not cover matroid free products. In a free product, the rank deficit in the first geometry determines which subsets of the second behave as Boolean flats. This changes the flag counts while preserving an exact calculation that does not require listing points.",
  "hypothesis": {
    "idea": "Test the ordered free product of M=PG(a−1,q) and N=PG(b−1,s), with rank r(X∪Y)=min(r_M(X)+|Y|,a+r_N(Y)). Search both q≫s and s≫q; reversing the factors changes the matroid.",
    "why": "Below a flat (E(M),D), the flats are of two types: (E(M),D′) for flats D′⊆D of N, and (F,B) with F a proper flat of M, B⊆D, and |B|−r_N(B)<a−r_M(F). The latter have lower interval [0,F]×Boolean(|B|). Thus the two contributions can grow at different rates and can be counted separately.",
    "compute": "For 2≤a,b≤6 with a+b≥7, test q,s independently in {2,3,4,8,16,64,256}. Count spanning k-subsets of a j-space by triangular inversion of binom((s^h−1)/(s−1),k)=Σ_j [h choose j]_s n(j,k); only k≤a+b−1 is needed. Use these counts and Gaussian flat multiplicities in the flag recurrence. Screen each gamma polynomial by exact Sturm count. For any deficit, report the ordered parameters and recompute H* by twisted-kernel inversion, verifying that its square-free part has fewer real roots than its degree."
  }
}
