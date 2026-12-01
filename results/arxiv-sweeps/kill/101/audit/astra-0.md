{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§1: “A graph is said to be reduced if no two vertices have the same set of neighbours. Let m(r) denote the maximum possible order of a reduced graph of rank r.” The range is “for every r ≥ 2”; (1.1) gives n(r) = 2^((r+2)/2) − 2 for even r and 5·2^((r−3)/2) − 2 for odd r. Unnumbered conjecture following (1.1): “Akbari et al. [2] conjectured that, in fact, m(r) = n(r).”",
  "reason": "The witness meets §2’s restriction to “simple graphs, which are graphs with no multiple edges or loops”. Its neighbour sets are {2}, {1}, and ∅: all three are distinct, so the single isolate satisfies §1’s definition of reduced. The adjacency rows (0,1,0), (1,0,0), and (0,0,0) have real rank exactly 2. Thus m(2) ≥ 3, whereas (1.1) gives n(2) = 2² − 2 = 2, refuting the equality as printed. The supplied text neither records this witness nor excludes it; reference [2] is listed as an “unpublished manuscript (2004)”, so its own convention is not established here.",
  "check_next": "Before claiming a refutation of the original 2004 conjecture, check [2] for a requirement that reduced graphs have no isolated vertices, or that isolated vertices be deleted before counting order. Deleting vertex 3 leaves K₂, whose order equals n(2)."
}
