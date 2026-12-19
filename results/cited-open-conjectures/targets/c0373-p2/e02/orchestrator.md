{
  "action": "deepen",
  "reason": "At n=60 the weakest depth-4 ratio was at k=37, well beyond the central window. Complete rows will test that region without assuming the weakest index stays at the same fraction of n.",
  "hypothesis": {
    "idea": "A first failure may occur in the intermediate right tail at a depth greater than four. Search complete rows for n=61 through 256 first, then extend the range in blocks.",
    "why": "The depth-4 stopping margin shrank across n=51,…,60. That does not imply failure: the next iterate might certify the row. Following each row until either outcome distinguishes the two.",
    "compute": "Batch the exact counts using Gessel's series D_k(z)=Σ_n Pr(LIS≤k)z^n/n!. Start with D_0=1 and D_1=Σ_n z^n/(n!)². Use the Toda identity D_{k+1}D_{k-1}=D_k(D_k′+zD_k″)−z(D_k′)²; retain D_1 through degree 2N for rows through N, dropping one degree per step. Recover P_{n,k}=(n!)²[z^n](D_k−D_{k-1}) and cross-check against the known n=60 row. Iterate L with zero boundaries until an entry is negative or the whole nonnegative row meets the stopping bound. If a negative appears, independently recompute the base counts on k−t,…,k+t from Gessel determinants and report (n,k,t) with the exact negative integer."
  }
}
