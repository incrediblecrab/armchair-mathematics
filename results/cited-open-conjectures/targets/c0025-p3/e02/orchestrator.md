{
  "action": "swarm",
  "reason": "The Tits line action gives an exact equality benchmark. A systematic class-fusion sweep can test its other maximal stabilizers and many unexamined groups at once, without guessing which action is closest.",
  "hypothesis": {
    "idea": "A different maximal stabilizer of the Tits group, a sporadic simple group, or a small-field classical simple group meets conjugacy classes of total mass greater than 236/325.",
    "why": "Coverage depends on the embedding of the stabilizer, not just its order or isomorphism type. The previous sporadic and classical searches tested selected actions rather than all available embeddings.",
    "compute": "Split the sweep into three batches: all Tits-group maximals; all sporadic maximals with known fusions or table of marks; and small-field classical simple groups, including Sp(2n,2) on cosets of O⁺(2n,2) and O⁻(2n,2) for n ≥ 3. For each verified fusion, let I be its set of distinct ambient class indices and compute D = |G| − Σ_{i∈I}|C_i|. Alternatively, sum the sizes of classes with zero fixed points in the coset permutation character. Reproduce the Tits equality as a control. For any strict hit, report G, the specific stabilizer embedding, the missed classes and their sizes, and the positive integer 89|G| − 325D. Leave ambiguous fusions unresolved rather than pooling their images."
  }
}
