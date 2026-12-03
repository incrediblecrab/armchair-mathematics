{
  "action": "deepen",
  "reason": "The unrestricted searches at n=8240, 8246, and 8247 need no new center-to-end identity. At p=4111 the first join has only 19, 25, and 26 central bits respectively, so even the largest fits a 13+13 split.",
  "hypothesis": {
    "idea": "Test whether any surviving end assignment on these three rows extends to a nonconstant profile of deficit at least four, without imposing reflection or sparsity.",
    "why": "Write n−3=2p+r with p=4111. For shifts s=0,1,2,3, the congruence (1−X)^(n−3) ≡ (1−X^p)^2(1−X)^r mod p leaves only F(p) through F(p+r+3) unknown once the ends are fixed. The same two half-sum tables serve every end assignment on a row; only the target changes.",
    "compute": "Resume from every end assignment surviving 8147. For r=15,21,22 respectively, join on all four W_s residues modulo 4111, retaining every match with its originating ends. Extend matches with 4099, 4093, then the eligible prime exposing the fewest unknown bits. Apply the exact B<1 closure as soon as the forced central zeros suffice. For any surviving full nonconstant profile, output its selected weights and compute integer M_j through the first nonzero term; only four leading exact zeros certify a counterexample."
  }
}
