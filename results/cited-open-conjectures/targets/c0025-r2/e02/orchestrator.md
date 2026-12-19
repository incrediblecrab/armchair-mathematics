{
  "action": "deepen",
  "reason": "The first round tested individual actions. A systematic sweep of tabulated maximal subgroups can test many more, with the Tits group equality case as a control.",
  "hypothesis": {
    "idea": "An untested maximal action of a sporadic or small-field simple group may have a stabilizer meeting classes of total mass greater than 236/325.",
    "why": "Even without a fusion map, class counts give a stronger sieve than element orders alone. If G has r classes of order d and H has s, then H misses at least max(0,r−s) of them. The sum of that many smallest ambient class sizes is a rigorous lower bound on the number of derangements of order d.",
    "compute": "Sweep available simple-group tables and their maximal subgroup embeddings. Sum the sieve over all orders; discard an action if the lower bound L satisfies 325L ≥ 89|G|. For survivors, compute D from the zero classes of the coset permutation character or the classes missed by a verified fusion. Recover 89/325 for the Tits octagon-line action. For any strict hit, report G, the embedded H, the degree, the missed classes and their sizes, and the exact inequality 325D < 89|G|. Keep unresolved embeddings separate from exclusions."
  }
}
