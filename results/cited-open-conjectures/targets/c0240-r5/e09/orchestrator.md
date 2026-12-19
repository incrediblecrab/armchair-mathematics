{
  "action": "deepen",
  "reason": "Audit 33, the smallest unresolved modulus. At 31, binary bases closed every case left by the mean bound. The order-three symmetry at 33 makes that hypothesis cheaper to test without assuming the family itself is symmetric.",
  "hypothesis": {
    "idea": "Every B in Z/33 with 3H>2 admits a binary basis certificate, where H is the sum of 2^(−|C∖B|) over distinct translates C≠B.",
    "why": "Write Z/33 as Z/11 × Z/3. Label (i,j) by T^j v_i, where T³=I on the |B|-dimensional binary space. Vertical translation then preserves rank, so only 11 horizontal translates need testing during the search. A successful basis also certifies the complementary target.",
    "compute": "Enumerate affine representatives with k=|B|≤16 and verify that orbit sizes sum to binom(33,k) at each k. Apply the exact 3H≤2 filter. For survivors, try T with b order-three 2×2 blocks and k−2b fixed coordinates, then unrestricted columns if needed. Save each successful matrix and verify rank k on all 33 translates. For unresolved masks, test both B and its complement separately by minimum-signature and second-pin bounds. Report unresolved cases explicitly; a failed basis search is not a counterexample."
  }
}
