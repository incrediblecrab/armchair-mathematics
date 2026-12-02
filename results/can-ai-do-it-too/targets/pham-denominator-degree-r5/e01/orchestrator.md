{
  "action": "deepen",
  "reason": "Theorem 1.2 makes a finite search decisive: two candidate fractions with numerator degree at most 2p, denominator degree at most p, and denominator constant term 1 are identical if they agree through x^(3p), by cross-multiplication.",
  "hypothesis": {
    "idea": "Summing the inverse-branch counts over all cyclic phases may cancel a denominator factor. Search primitive binary necklaces in increasing period p for this cancellation.",
    "why": "The needed coefficients can be computed exactly without assuming an observed stabilization plateau. Set t=3p and take m=kp>2t+2. For each phase b of P^k, the recurrent partition has positive parts m-i+b_i. An inverse move selects one distinct part r at least the current length minus one; the predecessor has length r. Length thus falls by at most one per move, so newly appended ones, even after subsequent increments, cannot become selectable within t moves. The resulting branch counts are independent of k beyond this bound.",
    "compute": "Label each original part by h=i-b_i. Enumerate paths using each label at most its multiplicity, branching once per distinct available label. The first choice satisfies h<=2-b_m; each next choice satisfies h_next<=h_previous+2. Thus only labels h<=2t matter. Sum length-d path counts across phases to obtain A_d, the number of states of level at most d, since every state has a unique forward trajectory. Use a_0=p and a_d=A_d-A_(d-1). Solve over the rationals for the least-degree Q with Q(0)=1 such that Q times the coefficient series vanishes in degrees 2p+1 through 3p. If deg Q<p, report P, the exact coefficient vector, Q, and the numerator from degrees 0 through 2p as the certificate."
  }
}
