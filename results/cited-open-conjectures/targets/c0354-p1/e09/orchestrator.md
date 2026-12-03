{
  "action": "deepen",
  "reason": "At slack 11, a trace-layer bound rules out every q≥300 for p≤q. That leaves only 44,551 pairs with 2≤p≤q≤299, and only the zero- and single-quintic branches can win. This also tests slack 10, since a counterexample there doubles at slack 11.",
  "hypothesis": {
    "idea": "Bound the number of middle traces in each fixed (a,b) layer before searching for an overweight clique. Any two traces in that layer, including a trace paired with itself, intersect in at least 2a points and omit at least 2b common points. Thus the layer contains at most M(11,2a,2b) traces, where M denotes maximum family size.",
    "why": "Write B for the best product count. Product split a gives B/2≥binom(p,a)binom(q,5−a). For j=5−a−b≥1 and q≥5, the layer's weight divided by B/2 is therefore at most M(11,2a,2b)(5−a)!/[b!(q−4)^j]. Summing by j gives coefficients (282,3796,28512,111168,245760) for j=1 through 5, using the smaller-slack maxima and Katona's bound on the axes. At q=300 the sum of these coefficients divided by 296^j is already below 1 and decreases thereafter. All lower layers together then weigh less than B/2; one quintic adds at most B/2.",
    "compute": "Verify the five coefficients and cutoff in exact arithmetic. For the remaining pairs, search first near ties between product splits. Batch branch certificates over parameter rectangles: a clique upper bound at the upper corner that is at most B at the lower corner certifies the whole rectangle by monotonicity. Subdivide unresolved rectangles. Report a counterexample only with its explicit trace list, all pair and self-pair witness checks, and exact integer weight strictly above every product split."
  }
}
