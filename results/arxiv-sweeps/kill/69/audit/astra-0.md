{
  "faithful": true,
  "refutes_paper": true,
  "known": true,
  "plausible_witness": true,
  "verdict": "known",
  "paper_statement": "§1, Introduction (unnumbered): “The Sparse half conjecture of Erdős ([6]) states that in a triangle-free graph on n vertices one can always find a vertex subset of size at least n/2 such that at most n²/50 edges have both of their endpoints in it.”",
  "reason": "At n = 5, the Introduction’s “size at least n/2” requires at least three vertices, while “at most n²/50 edges” permits no edge. The listed edges form exactly the simple triangle-free cycle 0–1–3–4–2–0; three independent vertices would require an unchosen vertex in each of three gaps around the cycle, but only two remain. The triple {0,1,4} spans only the edge {0,1}, so the minimum is exactly 1 > 25/50. Lemma 2.1 ([16]) already gives the lower bound “n² + 2qn, if p = 3” for induced subgraphs of the cycle blowup; (n,p,q) = (1,3,0) gives this very bound of one edge. The cited sparse-half formulation of Norin and Yepremyan [13] uses “⌊n/2⌋” vertices: the independent pair {0,3} qualifies, so the witness refutes the Introduction’s literal wording but not that formulation.",
  "check_next": "Check the half-size convention in Erdős [6] before attributing this rounding counterexample to his original conjecture."}
