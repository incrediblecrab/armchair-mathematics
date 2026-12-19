{
  "action": "deepen",
  "reason": "Test unrestricted sequences in G=C₄⊕C₂⁸, not just Golay-derived sequences. Here D=T=12. Appending the negative total to a 23-term sequence preserves the absence of a 12-sum: any 12-sum using the appended term has a complementary 12-sum avoiding it. This reduces the search to seven binary code problems.",
  "hypothesis": {
    "idea": "A counterexample exists exactly if one of seven split-weight avoidance problems admits a binary linear code. Write the 24 labels as (aᵢ+2bᵢ,tᵢ), with binary aᵢ,bᵢ and tᵢ∈F₂⁸. Let A={i:aᵢ=1}. Total sum zero forces |A| even; translating every label by 1 in C₄ lets us take |A|=0,2,…,12.",
    "why": "Use the code C={(x,b·x):Σxᵢtᵢ=0} in F₂²⁵. It contains (1²⁴,|A|/2 mod 2) and excludes (0²⁴,1). Its dimension can be taken to be 16: if larger, restrict the projected kernel to a 16-dimensional subspace containing 1²⁴ and use its eight parity checks as the new tags. Conversely, any such code is a graph and recovers valid labels. A word with split weights (i,j,z) on A, its complement, and the last bit represents a zero-sum exactly when i is even and z=i/2 mod 2.",
    "compute": "For each |A|, forbid those zero-sum profiles at i+j=12, and also at 4 and 20 by the k=3 sieve and complementation. First test integer split weight enumerators using the split MacWilliams identities, nonnegative integral dual counts, and symmetry under the required codeword. For surviving cases, search for actual generator matrices; a feasible enumerator alone is not a witness. From any realized code recover the labels, delete one term, and certify N₁₂=0 by indexed DP on the remaining 23."
  }
}
