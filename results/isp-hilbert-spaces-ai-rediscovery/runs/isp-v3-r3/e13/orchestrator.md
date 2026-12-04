{
  "action": "deepen",
  "direction": "P",
  "reason": "The last two epochs pursued notP. Return to genuine Krylov compressions and test a weaker condition than norm convergence of either anchor: both vectors may lose mass in the weak limit if the escaping parts occur at different Krylov indices.",
  "hypothesis": {
    "idea": "For a cyclic seed u, let P_j project onto span(u,…,T^(j−1)u) and let C_N be the compression to P_N H. Seek a characteristic-polynomial divisor q_N and unit vectors x_N in ran q_N(C_N), y_N orthogonal to that range, each with a fixed basis coefficient bounded away from zero. Seek cuts m_N and gaps g_N→∞ with m_N+g_N≤N, ‖(I−P_{m_N})x_N‖→0, and the truncated vectors P_{m_N+g_N}y_N relatively norm-compact. No compactness is required of the full sequence on either side.",
    "why": "On a common subsequence let x_N converge weakly to x and the truncated y_N converge in norm to y. Taking m_N→∞, the fixed coefficients give x,y≠0. For each fixed k, T^k P_{m_N}x_N lies below the cut m_N+g_N and agrees there with the compressed iterate. Hence ⟨y,T^k x⟩ is the limit of ⟨y_N,C_N^k x_N⟩, which is zero by invariance of ran q_N(C_N). The orbit closure of x is therefore nonzero and proper. The unresolved step is selecting the divisors and cuts, not passing to the limit.",
    "compute": "First formalize this separated-tail criterion in Lean. Then test selection on the Volterra operator with u=1, whose Krylov spaces are polynomial spaces and whose operator and adjoint have no eigenvectors. In the shifted Legendre basis, vary divisors with both degree and complementary degree growing; measure the two anchor coefficients and the middle-band norm ‖(P_{m_N+g_N}−P_j)y_N‖. The target is a bound tending to zero as j→∞ uniformly for large N, not just small residuals at individual dimensions."
  }
}
