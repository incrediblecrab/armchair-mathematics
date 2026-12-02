[
  {
    "idea": "At (k,q)=(22,5), every 11-edge weighted path might fail to complete to a 13-edge cycle with vanishing matching sums. The evidence favors equality, but this test exhausts the case without polynomial factorization.",
    "why": "Cut two adjacent edges of the weight cycle. No matching uses both, so all six matching sums are affine-linear in the two missing weights. This loses no circuits: expanding the log's odd-half identity gives the path matching terms with e_i=1/(h_i h_{i+1}) for i<13 and the wraparound terms with e_13=(h_2⋯h_12)/v.",
    "compute": "Normalize e_1=1 by homogeneity. Enumerate the 4^10 choices for e_2,…,e_11 and compute the six linear equations for e_12,e_13 by the path matching recurrence. The size-one equation fixes their sum, so trying all four nonzero e_12 values also covers every rank-deficient system. Reject e_13=0.",
    "progress_signal": "Report the exact number of nonzero completions. Zero excludes every 26-circuit; for a positive count, recover one increment word and replay all 26 incidences under (1)."
  },
  {
    "idea": "At (26,8), the known F₄ construction for n=15 does not descend by field inclusion. An absolute-trace obstruction over F₈ might leave no completely peelable word.",
    "why": "In the log's odd split, normalize c=1 since gcd(15,7)=1, then make b monic by inverse scaling of the two move types. Now be=1+s(s⁷+d)d. Modulo b, the element Y=d/s⁷ must satisfy Y²+Y=s⁻¹⁵. In particular s+1 cannot divide b: at s=1 the right side has absolute trace one over F₈.",
    "compute": "Enumerate monic degree-seven b with b(0)≠0; there are at most 8^7 candidates before sieving. Keep only irreducible factors f for which s⁻¹⁵ has absolute trace zero in F₈[s]/f. Lift both roots through every required power of f (the derivative is 1), combine by CRT, and take d=s⁷Y mod b of degree below seven. Divide for e and apply the full shear-peeling test.",
    "progress_signal": "Count complete peelings, not just trace-admissible divisors. One peeling replayed under (1) settles equality at length 30; zero after all divisors and root choices certifies a counterexample."
  },
  {
    "idea": "At (28,7), every 16-move half that passes all scalar evaluations might still have a nonzero polynomial defect invisible on F₇.",
    "why": "Group the half into eight pairs (a_i,b_i), put M_i(s)=[[1+s a_i b_i,a_i],[s b_i,1]], A=∏M_i, and u=∏a_i b_i. The exact even-half condition is R=A₁₁−A₂₂−u s⁸=0. Its degree is at most seven and R(0)=0. Thus passing the six nonzero field evaluations means precisely R=λ(s⁷−s), not necessarily R=0.",
    "compute": "Normalize a_1=b_1=1 by independent move scaling, which only rescales s on the diagonal. Split after four pairs: 6^6 prefixes and 6^8 suffixes. At each nonzero t, group suffixes by M_suffix(t) divided by their increment product; build compatible-suffix bitsets for each normalized prefix matrix. Intersect the six masks in blocks, then compute λ=−R′(0) for every survivor.",
    "progress_signal": "The certificate is the histogram of λ over all scalar survivors. An empty λ=0 bin excludes every 32-circuit. A member of that bin gives the half h to replay as (h,−h) under (1)."
  }
]
