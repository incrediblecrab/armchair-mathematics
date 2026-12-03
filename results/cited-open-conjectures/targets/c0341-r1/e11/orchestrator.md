{
  "action": "deepen",
  "reason": "Test complementary-path subdivisions of the octahedron for every k at once. The octahedron has only 64 terminal membership patterns, and normalizing lengths turns both odd girth and fractional colorability into linear constraints. This tests arbitrary dual weights without guessing them.",
  "hypothesis": {
    "idea": "Replace each edge e of the octahedron by two private paths of lengths p_e and g−p_e, where g=2k+3 and p_e is even, 2≤p_e≤g−1. Look for an eligible length vector outside the fractional-coloring region.",
    "why": "Set q=1/g and x_e=p_e/g. Odd girth is at least g exactly when, for every simple core cycle C and every odd-cardinality F⊆E(C), Σ_{e∈F}(1−x_e)+Σ_{e∈E(C)∖F}x_e≥1. The cycles formed by a single path pair already have length g.",
    "compute": "Form the bounded relaxation with those inequalities, 0≤q≤1/7 and 2q≤x_e≤1−q. Test its vertices up to symmetry. The exact coloring LP uses nonnegative masses z_S on terminal subsets, totaling 1−2q, with each terminal marginal (1−3q)/2. For each edge e require x_e−2q≤Σ_{S splitting e}z_S≤x_e; these are precisely the two path-extension bounds. If every vertex passes, convexity excludes the whole family. For a failed vertex, extract a separating inequality and multiply it by g to search for integer odd g≥7 and even p_e violating it. Only report a counterexample after expanding that graph and verifying integer weights with kW>(2k+1)α_w."
  }
}
