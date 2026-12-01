{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§10.1, “Explicit expansions for hooks” (unnumbered, following Conjecture 10.1): “It would follow from an inertness property: for a cycle γ on T ⊂ [n], a point k ∉ T at distance at least 2 from T appears to be a fixed point of every w in the support of x_γ det x[Tᶜ, Tᶜ], with deletion of k giving the corresponding coefficients in Sₙ₋₁, if min T < k < max T, or no two elements of T are adjacent, or γ is an adjacent transposition and k is at distance at least 3 (checked for 2- and 3-cycles with n ≤ 8).”",
  "reason": "Equation (2) in §2.2 gives “d_f = ∑_{w∈S_n} f(C′_w(1)) Imm_w”, with “δ_v(C′_w(1)) = P_{v,w}(1)”, so expanding the determinant gives exactly the extracted coefficient, with the sign on Tᶜ alone. Deletion agrees with §2.2’s “order-preserving bijections of R and C with [|R|]”, and a single cycle interchanging two consecutive letters is an adjacent transposition. Here (1 2 3 7) cycles all of T, 5∉T, d=2 and 1<5<7, so the interior alternative requires A=0 because w(5)=3. The six extensions have the form 237abc1 with {a,b,c}={4,5,6}; Bruhat comparison of the first five entries forces c=6 because that prefix of w contains only one value ≥6. For the survivors 2374561 (+) and 2375461 (−), cancelling the successive common extreme values 1, 7 and 6 reduces their KL polynomials to P_{1234,3412}=1+q and P_{1243,3412}=1, giving A=2−1=1. The §10.1 parenthesis “(checked for 2- and 3-cycles with n ≤ 8)” reports a test range, not a hypothesis or a recorded exception; the witness refutes the unnumbered inertness property, not Conjecture 10.1 itself.",
  "check_next": "No separate checker verdict was supplied; verify directly by the ordinary S₇ KL recurrence that P_{2374561,4572361}(q)=1+q and P_{2375461,4572361}(q)=1."
}
