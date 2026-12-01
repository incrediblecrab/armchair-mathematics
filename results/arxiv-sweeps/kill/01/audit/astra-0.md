{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§7: “Conjecture. For every prime power m, every Singer ruler is the only shortest point of its chamber.” §10, Open problems, last bullet: “Prove the conjecture of Section 7 for all prime powers, for instance by structured dual certificates as for the Conway–Guy and Bohman sets in [12]; and ask the same for the rulers of Bose [4] and Ruzsa [15].”",
  "reason": "The Bose analogue carries over §7’s “every multiple t·D with gcd(t, q) = 1” and “cut at the largest gap”; §2 fixes “the order of all differences” under Definition 1’s “0 = x1 < … < xn”, “xj − xi ≥ 1” and “|(xj − xi) − (xl − xk)| ≥ 1”. Over F₇ the quadratic has nonsquare discriminant 3, and T⁸ = 3 gives T¹⁶ = 2 and T²⁴ = −1, proving that T has order 48. Iterating T(a+bT) = 4b+(a−b)T gives Bose exponents {1,5,11,12,14,26,31}; multiplying by the unit 5 modulo 48 gives {5,7,11,12,22,25,34}, whose wraparound gap 19 exceeds the largest internal gap 10, so translating 5 to 0 gives the stated cut. In the cut’s indexed difference order, the 21 comparison difference numerators are [5,10,17,22,27,32,37,42,47,52,59,64,69,74,84,91,101,106,111,133,143]; their minimum and least spacing are both 5, so division by 5 gives a ruler in the same chamber of length 143/5 < 29. This answers the Bose question negatively, not the Singer conjecture; §10, Note added, 25 November 2026, says of Ma and Zhang [23]: “For the rulers of Bose and Ruzsa they give counterexamples to the corresponding statement. The proof and the counterexamples were checked for this note.”",
  "check_next": "Compare the normalized q = 7 cut and comparison marks with [23] before claiming that the identical witness was published; the quoted note establishes the prior negative answer without identifying the coordinates."
}
