{
  "action": "deepen",
  "direction": "notP",
  "reason": "At 16 inputs, complementation pairs every odd Fourier mask of size ≤7 with one of size ≥9. This makes the odd degree-seven search an exact binary congruence problem. A solution with singleton sum 85/32 would suffice, since 85² > 7·32².",
  "hypothesis": {
    "idea": "Search on the even-parity half of the cube only. Choose antipodal representatives E and O on the even and odd halves. For y∈O and x∈E put M[y,x]=Σ_{|S| odd, |S|≤7} χ_S(y)χ_S(x). Then U=M/2¹⁴ maps even-half values to their unique odd degree-≤7 extension on the odd half.",
    "why": "The low odd characters are orthogonal bases on both sets of representatives, so U is orthogonal. Start from the dictator g=x₁ and write f_E=g_E+2b with b_x∈{0,−g(x)}. The extension is Boolean exactly when Mb≡0 mod 2¹⁴ coordinatewise: this makes every entry of g_O+2Ub an odd integer, and orthogonality makes its squared norm exactly |O|, forcing every entry to be ±1. The singleton objective is linear in b and determined entirely on E.",
    "compute": "Encode the congruences by lifting one binary digit at a time, imposing the singleton target and the surviving layer counts. Screen proposed symmetry groups by layer-orbit sizes before compressing: the (85,−199,255,−173)/32 profile forces 463 positive triples, ruling out two 7-cycles with just two fixed coordinates. Check any witness by an exact Walsh transform, then formalize the witness and balanced amplification in Lean; infeasibility under a symmetry rules out only that symmetry class."
  }
}
