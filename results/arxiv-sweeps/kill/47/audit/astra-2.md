{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§10.1, “Explicit expansions for hooks” (unnumbered property following Conjecture 10.1): “It would follow from an inertness property: for a cycle γ on T ⊂ [n], a point k ∉ T at distance at least 2 from T appears to be a fixed point of every w in the support of x_γ det x[T^c, T^c], with deletion of k giving the corresponding coefficients in S_{n−1}, if min T < k < max T, or no two elements of T are adjacent, or γ is an adjacent transposition and k is at distance at least 3 (checked for 2- and 3-cycles with n ≤ 8).”",
  "reason": "By §2.2, “δ_v(C′_w(1)) = P_{v,w}(1)”, so expanding the complementary determinant gives exactly the extracted signed sum. Here γ=(1 2 3 7) is a single cycle on T, and k=5 lies outside T at distance 2 with 1<5<7, yet w=4572361 sends 5 to 3. Of the six extensions 237abc1 with abc permuting 456, the four with c≠6 fail the Bruhat prefix test: their first five entries contain both 6 and 7, whereas those of w contain 7 but not 6. For the positive term 2374561 and the negative term 2375461, cancelling the shared extremal values 7, then 6, then 1 reduces the KL polynomials to P_{1234,3412}=1+q and P_{1243,3412}=1, giving A=2−1=1 rather than 0. The §10.1 parenthesis “checked for 2- and 3-cycles with n ≤ 8” reports the range tested; it neither excludes nor records this 4-cycle witness. The contradiction is to the unnumbered inertness property, not the pair formula headed “Conjecture 10.1. Let i < j.”",
  "check_next": "For an independent check, apply the ordinary S₇ KL recurrence directly to (2374561,4572361) and (2375461,4572361); the expected polynomials are 1+q and 1, respectively."
}
