{
  "action": "swarm",
  "reason": "A deficit of at least four is equivalent to four exact integer moment equations. Reflection makes two equations automatic, so structured profiles can be searched much farther than unrestricted ones. Both searches are worth running: a counterexample need not have reflection symmetry.",
  "hypothesis": {
    "idea": "Search reflection-symmetric profiles and, for odd n, reflection-complementary profiles. Independently search unrestricted profiles at smaller n and sparse unions of reflection pairs at larger n.",
    "why": "Set G(k)=2F(k)-1 and M_j=Σ_k (-1)^k binom(n,k)(2k-n)^j G(k). For n≥4, M_0=M_1=M_2=M_3=0 exactly when deg(q_F)≤n-4, by binomial finite-difference orthogonality. If G(n-k)=sG(k), reflected terms cancel whenever s(-1)^(n+j)=-1, leaving only two moments to test.",
    "compute": "Use exact meet-in-the-middle signed-vector sums, fixing G(0)=1 by output complementation and excluding the constant profile. Target n≤40 unrestricted and n≤80 with reflection; use sparse pair selections beyond that. For every hit, report n and the support of F, then independently compute a_t=Σ_{k=0}^t (-1)^(t-k) binom(t,k)F(k). The largest t with a_t≠0 certifies the exact degree."
  }
}
