{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§7, Singer rulers: “We call these rulers, cut at the largest gap, Singer rulers.” “Conjecture. For every prime power m, every Singer ruler is the only shortest point of its chamber.” §10, Open problems, last bullet: “Prove the conjecture of Section 7 for all prime powers, for instance by structured dual certificates as for the Conway–Guy and Bohman sets in [12]; and ask the same for the rulers of Bose [4] and Ruzsa [15].”",
  "reason": "The extraction spells out the Ruzsa branch of §10’s “ask the same”, using §7’s “every multiple t·D with gcd(t, q) = 1”, §2’s “a choice of the order of all differences”, and Definition 1’s “real numbers 0 = x1 < … < xn with xj − xi ≥ 1 for all i < j and |(xj − xi) − (xl − xk)| ≥ 1 for all pairs (i, j) ≠ (k, l) with i < j and k < l.” For the odd prime 5, the powers of 2 cycle through (1,2,4,3); with unit multiplier 1 the CRT residues in index order are (16,17,14,3) modulo 20. The cyclic gaps starting at 3 are (11,2,1,6), so the unique largest gap ends at 14 and the translated cut is (0,2,3,9). In index-pair order (23,12,13,34,24,14), the cut has differences (1,2,3,6,7,9) and the rival (0,2,3,7) has (1,2,3,4,5,7), proving both are 1-separated in the same chamber with 7 < 9. This answers the Ruzsa question negatively without refuting the Singer conjecture; §10, Note added, 25 November 2026, says of Ma and Zhang [23]: “For the rulers of Bose and Ruzsa they give counterexamples to the corresponding statement. The proof and the counterexamples were checked for this note.”",
  "check_next": "Compare the cut and rival with the explicit Ruzsa counterexample in [23] before claiming that this exact pair, rather than the negative answer, was already recorded."
}
