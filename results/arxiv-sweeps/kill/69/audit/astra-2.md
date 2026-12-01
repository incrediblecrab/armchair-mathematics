{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered): “The Sparse half conjecture of Erdős ([6]) states that in a triangle-free graph on n vertices one can always find a vertex subset of size at least n/2 such that at most n²/50 edges have both of their endpoints in it.”",
  "reason": "At n = 5, “size at least n/2” (§1) means at least three vertices. The listed edges form exactly the simple triangle-free cycle 0–1–3–4–2–0; three independent vertices would need three distinct unchosen successors around the cycle, but only two vertices would remain. The triple {0,3,4} spans only the edge 3–4, so the minimum is exactly 1 > 25/50, refuting the printed sentence. Lemma 2.1 ([16]) already gives this obstruction: for “an induced subgraph of order pn + q of the n-blowup of C₅”, its lower bound “n² + 2qn, if p = 3” gives 1 at (n,p,q) = (1,3,0). The cited formulation in [13], “Sparse halves in dense triangle-free graphs”, uses ⌊n/2⌋ vertices instead; the independent pair {0,3} meets that bound.",
  "check_next": "Check the parity and rounding convention in Erdős [6] before attributing the Introduction’s ceiling requirement to the original conjecture."
}
