{
  "action": "deepen",
  "reason": "At 8277, the two surviving boundary words give a short join, and the factorization 8277 = 2·4139−1 gives an independent exact count constraint on every asymmetric profile. Both can prune the search without assuming reflection symmetry.",
  "hypothesis": {
    "idea": "Test whether either normalized boundary word, 0000 or 0010, extends to a nonconstant profile at n=8277.",
    "why": "Set p=4139 and D_k=F(k)−F(n−k) for 0≤k<p. The folded M_0 coefficient is (−1)^k C(2p−1,k)=∏_{i=1}^k(1−2p/i)≡1−2pH_k mod p², where H_k=Σ_{i=1}^k 1/i mod p. Thus M_0=0 forces ΣD_k=0 exactly: the sum is divisible by p and D_0=0 makes its magnitude less than p. Substituting back gives a second constraint, ΣH_kD_k≡0 mod p.",
    "compute": "Join each boundary word with the 2069 equalities and the four shifted difference rows from 8274=2·4133+8=2·4129+16. Fold the surviving assignments. Enumerate D with the exact count, harmonic congruence, and centered moments of orders 0 and 2; enforce orders 1 and 3 on the paired sums, including the D=0 branch. For any nonconstant completion, output its support and recompute all four original integer moments directly. If neither word extends, record only the exclusion at 8277."
  }
}
