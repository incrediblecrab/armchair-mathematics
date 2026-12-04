{
  "action": "deepen",
  "reason": "Test slack ten. The reported coefficient budgets already exclude every p≥171 when p≥q, leaving only 14,535 parameter pairs before filtering. The degree-four terms admit a joint bound on just 60 labeled traces.",
  "hypothesis": {
    "idea": "In an unsaturated table, the five degree-four coefficients cannot independently attain their budgets. Compute their exact maximum weighted sum over mutually compatible top rows, then search the full tables only for surviving parameters.",
    "why": "For a Newton term B=C(p−1,i)C(q−1,j), choose the product split h=5−j. Then B/M≤h!/(i! p^(5−i−j)). Summing the reported budgets gives score/M≤156/p+2338/p²+19488/p³+80928/p⁴+122880/p⁵, which is below one at p=171 and decreases thereafter. For a top row with caps (i,4−i), a prefix cut witnessing its self-test has at most one prefix hole and suffix one combined. Its trace is therefore [2i], [2i+2], a one-element extension of [2i], or a one-element deletion of [2i+2]: exactly 12 distinct traces per split.",
    "compute": "Enumerate the compatible cliques of the 60 top labels once, forbidding two labels on the same trace. For each 1≤q≤p≤170, weight label i by C(p−1,i)C(q−1,4−i); add the maximum clique weight to the degree-zero through degree-three budget bound. Discard bounds ≤M. For survivors, branch on top labels and solve the remaining layer problem with integer clique-price bounds or exact search. Certify any strict gain by giving the filled table, checking both trace inequalities including self-pairs, and comparing its exact cardinality with every product split."
  }
}
