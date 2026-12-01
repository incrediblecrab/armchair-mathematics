{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered): “The Sparse half conjecture of Erdős ([6]) states that in a triangle-free graph on n vertices one can always find a vertex subset of size at least n/2 such that at most n²/50 edges have both of their endpoints in it.”",
  "reason": "In §1, “at least n/2” requires at least three vertices when n=5, with no parity exception in the quoted statement. The listed edges form exactly the simple triangle-free cycle 0–1–3–4–2–0. Three independent vertices would need three unchosen vertices separating them around the cycle, but only two remain; {0,1,4} spans exactly the edge 01, so the minimum is 1 > 25/50. Lemma 2.1 ([16]) already gives the lower bound “n² + 2qn, if p = 3” for “the n-blowup of C₅”, which gives 1 at n=1 and q=0. The cited source [13], “Sparse halves in dense triangle-free graphs”, uses ⌊n/2⌋ vertices: the independent pair {0,4} qualifies, so that formulation excludes the rounding obstruction even though it refutes §1 as printed.",
  "check_next": "Check the parity and rounding convention in Erdős [6] before attributing the refuted ceiling formulation to Erdős himself."
}
