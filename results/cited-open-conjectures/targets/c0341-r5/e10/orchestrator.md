{
  "action": "deepen",
  "reason": "At k=3, a 24-face obstruction must contain a 4-cycle enclosing six 9-faces. If every such disk extends the three extremal rim laws, conditioning on the rim excludes the entire 24-face case.",
  "hypothesis": {
    "idea": "Every odd-girth-9 disk with a 4-cycle rim and six internal 9-faces extends each diagonal-pair probability vector (3,3)/7, (2,3)/7 and (3,2)/7 with all vertex marginals 3/7.",
    "why": "The search is small after suppressing degree-two interior vertices. The disk has 24 vertices and 29 edges, so its total degree excess above two is 10. At least two rim vertices attach to the interior by 2-connectivity, leaving at most eight interior branch vertices and hence at most 12 vertices in the suppressed core.",
    "compute": "Enumerate rim-marked plane cores up to symmetry, retaining parallel paths. Assign positive path lengths with unit rim edges and facial sums nine; reject nonsimple expansions and odd cycles shorter than nine. For each rim law, fix representative boundary triples and solve the (7:3)-coloring constraints on branch triples: a path of length 2s requires overlap at least 3−s, and one of length 2s+1 requires overlap at most s. Verify successful colorings on the expanded disks. For any failed discrete test, solve the exact rational independent-set LP with that rim law prescribed. A missing law is only an interface obstruction; claim a counterexample only for a complete graph with verified integer weights satisfying 3W>7A."
  }
}
