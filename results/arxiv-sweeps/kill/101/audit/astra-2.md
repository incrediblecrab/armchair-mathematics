{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§1, before (1.1): “A graph is said to be reduced if no two vertices have the same set of neighbours. Let m(r) denote the maximum possible order of a reduced graph of rank r.” The range is “for every r ≥ 2”; (1.1) gives n(r) = 2^((r+2)/2) − 2 for even r and 5·2^((r−3)/2) − 2 for odd r. Unnumbered conjecture immediately after (1.1): “Akbari et al. [2] conjectured that, in fact, m(r) = n(r).”",
  "reason": "The finite undirected graph with one edge meets the §2 convention: “Throughout this paper, we restrict to simple graphs, which are graphs with no multiple edges or loops.” Its open neighbourhoods are {2}, {1}, and ∅, all distinct: the quoted definition of reduced forbids two isolated vertices, not one. Its adjacency rows are (0,1,0), (1,0,0), and (0,0,0), so its real rank is exactly 2. Thus m(2) ≥ 3, whereas (1.1) gives n(2) = 2² − 2 = 2. This refutes the statement as printed; the supplied text does not report the witness or establish that a cited source already excludes it.",
  "check_next": "Before claiming a refutation of the original conjecture, check [2] and [14] for a standing exclusion of isolated vertices or zero adjacency rows. Under that convention vertex 3 is inadmissible, and deleting it leaves K₂ of order n(2)."
}
