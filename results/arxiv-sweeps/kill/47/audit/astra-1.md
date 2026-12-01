{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§10.1, “Explicit expansions for hooks” (unnumbered, after Conjecture 10.1): “It would follow from an inertness property: for a cycle γ on T ⊂ [n], a point k ∉ T at distance at least 2 from T appears to be a fixed point of every w in the support of x_γ det x[Tᶜ, Tᶜ], with deletion of k giving the corresponding coefficients in S_{n−1}, if min T < k < max T, or no two elements of T are adjacent, or γ is an adjacent transposition and k is at distance at least 3 (checked for 2- and 3-cycles with n ≤ 8).”",
  "reason": "By §2.2, equation (2), “d_f = ∑_{w∈S_n} f(C′_w(1)) Imm_w”, with “δ_v(C′_w(1)) = P_{v,w}(1)”, so expanding the complementary determinant gives exactly the extracted sum, with no sign from γ. Increasing relabelling matches §2.2’s convention “through the order-preserving bijections of R and C with [|R|]”. Here γ=(1 2 3 7) cycles all of T, and 5∉T satisfies d=min(4,3,2,2)=2 and 1<5<7, yet w(5)=3. Of the six completions 237abc1, only 2374561 and 2375461 lie below w in Bruhat order: the first five entries of w contain only one value ≥6, forcing c=6, and both remaining completions pass the prefix test. Cancelling the common extremal entries 7, then 1, then 6 reduces their ordinary KL polynomials to P_{1234,3412}=1+q and P_{1243,3412}=1, so the signed coefficient is 2−1=1 rather than 0. The §10.1 parenthetical “checked for 2- and 3-cycles with n ≤ 8” neither records nor excludes this 4-cycle; the witness refutes the proposed inertness property, not numbered Conjecture 10.1.",
  "check_next": "No separate checker verdict was supplied; independently verify the two nonzero polynomials directly in S₇ by applying the ordinary KL recurrence to (2374561,4572361) and (2375461,4572361)."
}
