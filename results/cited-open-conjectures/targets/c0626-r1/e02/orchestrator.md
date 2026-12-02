{
  "action": "deepen",
  "reason": "Use the cyclic lift to target a necessary condition the first round did not exploit. Put M=kn≥D(G), L=M+D(G)−1, and H=G⊕C_M. Since L<2M, a length-L sequence (g_i,1) is zero-sum-free in H exactly when the g_i have no M-term zero sum. Thus D(H)>L is necessary; the extra condition to test is whether a long zero-sum-free sequence fits in one fiber.",
  "hypothesis": {
    "idea": "Strict Davenport lower-bound constructions in mixed-prime groups H may contain L terms in a single fiber π⁻¹(1) for some quotient π:H→C_M, even when the displayed cyclic coordinate is not constant.",
    "why": "Start with (G,M,L)=(C₃⁷,15,29), (C₄⁹,28,55), and (C₅¹¹,45,89). In each case the p-group formula gives D(G)=M exactly, so a fiber witness refutes the conjecture at its first predicted index. The last case also tests a prime absent from the reported searches.",
    "compute": "For explicit zero-sum-free constructions T in each H of length at least L, maximize the number of terms satisfying π(a)=1 over homomorphisms H→C_M, counting multiplicities. Discard terms of order below M before the fiber search. If L terms fit, retain them, choose one retained term b, and output g_i=a_i−b in ker π≅G. Verify the exact indexed count [z^M[0]]∏_i(1+z[g_i])=0. If a construction misses, record its maximum fiber size rather than treating D(H)>L alone as a witness."
  }
}
