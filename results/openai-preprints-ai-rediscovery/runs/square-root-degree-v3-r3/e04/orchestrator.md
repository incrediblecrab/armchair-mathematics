{
  "action": "deepen",
  "direction": "bound",
  "reason": "Signed coordinate identification gives a route from the thirteen-bit certificate to a dimension-free bound: every odd Boolean function of degree at most five should satisfy L ≤ 17/8. This would close the entire odd quintic seed search, without claiming P for higher degrees.",
  "hypothesis": {
    "idea": "Take a least-dimension odd quintic with L > 17/8. Scale Fourier coefficients by 16; write a_i for singleton coefficients, A = 16L, b_i for the sum of cubic coefficients incident to i, and C_ij for the sum incident to both i and j. Folding x_i onto ±x_j preserves oddness and the degree cap. The two folded singleton totals are A + C_ij and A − 2a_i − C_ij.",
    "why": "Both folded totals are even integers at most 34, so a_i ≥ A − 34 for every i. The thirteen-bit obstruction gives n ≥ 14. Now A ≥ 36 is even and n(A − 34) ≤ A, forcing A = 36 and 14 ≤ n ≤ 18. Some a_i = 2; for that i both folds must equal 34, hence C_ij = −2 for every j and 2b_i = −2(n−1). Booleanity gives 2a_i + b_i ≡ 0 mod 4, forcing n ≡ 1 mod 4. Only n = 17 remains.",
    "compute": "Close n = 17 by double counting: the excess ∑(a_i−2) is only 2, so every pair has C_ij = −2 except possibly one pair with both a_i = 3. Its only other allowed value is −4 by fold parity. Thus ∑_{i<j} C_ij is −272 or −274, neither divisible by 3, although each cubic is counted three times. Formalize the fold identities and evenness of A via zero-one Möbius inversion. For the vertex congruence, write c_i for the incident quintic sum: a_i+b_i+c_i is divisible by 16 by a one-bit difference, and a_i+3b_i+5c_i is divisible by 8 by differencing the cube Laplacian of 16f. Finish the Fourier-to-shell bridge for the supplied thirteen-bit certificates."
  }
}
