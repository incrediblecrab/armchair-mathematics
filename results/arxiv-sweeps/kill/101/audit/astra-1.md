{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§1, before (1.1): “A graph is said to be reduced if no two vertices have the same set of neighbours. Let m(r) denote the maximum possible order of a reduced graph of rank r.” Unnumbered conjecture immediately after (1.1): “Akbari et al. [2] conjectured that, in fact, m(r) = n(r).”",
  "reason": "The one-edge graph meets §2’s restriction to “simple graphs, which are graphs with no multiple edges or loops”. Its open neighbourhoods are {2}, {1} and ∅, all distinct: one empty neighbourhood does not violate the quoted definition. Its adjacency rows are (0,1,0), (1,0,0) and (0,0,0), so its real rank is exactly 2. This falls within §1’s “for every r ≥ 2”, yet (1.1) gives n(2) = 2^((2+2)/2) − 2 = 2, while the witness gives m(2) ≥ 3. No mention or exclusion of this witness is evident in the supplied paper; reference [2] is listed as an “unpublished manuscript (2004)”, so its own convention is unverified.",
  "check_next": "Check [2] and [14] for whether isolated vertices are discarded before counting the order. Deleting vertex 3 leaves K₂ of order n(2), so that convention would protect the historical conjecture but not the statement as printed."
}
