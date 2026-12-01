{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§10, Open problems, last bullet: “Prove the conjecture of Section 7 for all prime powers, for instance by structured dual certificates as for the Conway–Guy and Bohman sets in [12]; and ask the same for the rulers of Bose [4] and Ruzsa [15].” §7, Singer rulers: “We call these rulers, cut at the largest gap, Singer rulers.” §7, Conjecture: “For every prime power m, every Singer ruler is the only shortest point of its chamber.”",
  "reason": "The extraction applies §10’s “ask the same” to the standard CRT Ruzsa family, retaining §7’s “every multiple t·D with gcd(t, q) = 1” and §2’s “order of all differences”; the witness refutes the affirmative Ruzsa answer, not the Singer conjecture. For the odd prime 5, the powers of 2 run through 1,2,4,3 modulo 5, and the CRT residues in exponent order are 16,17,14,3 modulo 20, unchanged by the unit 1. In sorted order 3,14,16,17 the cyclic gaps are 11,2,1,6, so the unique largest gap ends at 14 and the translated cut is (0,2,3,9). In index-pair order (23,12,13,34,24,14), the cut has differences (1,2,3,6,7,9) and (0,2,3,7) has differences (1,2,3,4,5,7): both lists start at 1 and increase by at least 1, so the length falls from 9 to 7 within the same chamber. §10, Note added, 25 November 2026, says of Ma and Zhang [23]: “For the rulers of Bose and Ruzsa they give counterexamples to the corresponding statement. The proof and the counterexamples were checked for this note.”",
  "check_next": "Compare the cut and shorter ruler with the explicit examples in Ma and Zhang [23] before attributing this exact pair to them; the quoted note records the negative answer without specifying their parameters."
}
