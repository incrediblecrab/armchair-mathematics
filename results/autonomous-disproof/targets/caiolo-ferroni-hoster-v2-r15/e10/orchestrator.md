{
  "action": "deepen",
  "reason": "Combine the binary fiber constructions with the split search’s flag additivity. On a nonuniform binary matroid, independently merging selected groups of hyperplanes changes their contributions without changing any lower flats. Unlike mixing the two endpoint polynomials, every switch pattern is realizable.",
  "hypothesis": {
    "idea": "Start with a full-rank two-mask binary matroid N of rank 11 and truncate to rank 9. Identify a 10-dimensional subspace of the ambient dual with F₄⁵. Its 341 F₄-lines U are pairwise disjoint binary 2-spaces. Let F_U be the columns in U⊥, retaining those F_U of rank 9. For any chosen subset of switches, forbid the independent 9-sets contained in a chosen F_U.",
    "why": "Distinct F_U intersect in rank at most 7. Thus an independent 8-set A lies in at most one chosen F_U. If it does, any allowed basis has a column outside that flat; otherwise ordinary binary augmentation applies. This proves exchange. A switch therefore replaces precisely the rank-8 flats inside F_U by one hyperplane, and corrections from different switches add exactly.",
    "compute": "For each S ⊆ {1,…,7}, the switch changes the flag count indexed by S ∪ {8} by f_{N|F_U}(S) − f_{N|F_U}(S ∪ {8}); all counts omitting 8 stay fixed. Convert each correction to gamma coefficients once and group identical corrections by multiplicity. Vary the spread orientation and search integer switch counts, targeting rational t where G′(t)² − G(t)G″(t) < 0, an exact obstruction to real-rootedness. For any hit, publish the masks, spread and selected lines, then independently verify by reduced-kernel inversion and squarefree Sturm count."
  }
}
