{
  "action": "deepen",
  "reason": "Search unrestricted profiles starting at n=214. Primes above n/2 give four modular constraints involving only the two ends of the profile. Processing those primes in descending order lets each new constraint prune partial profiles before any middle weights are assigned.",
  "hypothesis": {
    "idea": "For each odd prime n/2<p≤n, put s=n−p and v_k=(−1)^k C(s,k)((2k−s)^j)_{j=0}^3. Lucas's theorem gives the necessary vector equation Σ_{k=0}^s v_k[F(k)−F(p+k)]=0 mod p. It couples only the outermost s+1 weights on each side, with no reflection or sparsity assumption.",
    "why": "Writing L_k=F(k) and R_k=F(n−k) makes the bracket L_k−R_{s−k}. When the next smaller prime increases s by g, only 2g new bits enter. Their coefficient vectors are identical across surviving prefixes, so meet-in-the-middle tables can be reused; only the required residue changes.",
    "compute": "Cross-check the modular filter against direct enumeration at small n, then scan n=214 through 512 in order. Fix F(0)=0 by complementation. At each prime retain every assignment matching all four residues, including every assignment with a colliding table key. Finish the unassigned middle by meet-in-the-middle on the four exact integer moments. For a nonconstant hit, report n, its support, and the four recomputed integer zeros. Otherwise report only dimensions exhaustively completed."
  }
}
