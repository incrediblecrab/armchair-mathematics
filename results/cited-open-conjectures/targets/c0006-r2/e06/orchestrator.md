{
  "action": "deepen",
  "reason": "At (4,8), an avoiding colouring on 24 vertices is certified. An unrestricted decision on 25 vertices therefore either produces a counterexample or proves equality. The last-vertex criterion tested on the known parent is exact and can be applied to all prefixes.",
  "hypothesis": {
    "idea": "Some avoiding 24-vertex prefix, not necessarily the known parent, admits a 25th vertex. Search all prefixes while choosing only the leftmost blue neighbour p of vertex 25, rather than its entire neighbourhood.",
    "why": "For p≤24, the forced red neighbours are F={1,…,p−1} together with every s>p that starts a blue AP₆ in the prefix. Indeed, p,25 followed by that AP₆ gives a blue AP₈ if s is blue to 25; conversely, every new AP₈ has such a six-vertex tail. Making exactly F red is therefore safe for blue and minimizes red edges. It creates a red MC₄ exactly when some red path a<b<c has both a and c in F. The all-red case is F=[24].",
    "compute": "Split unrestricted SAT by p=1,…,24 plus the all-red case. Require the prefix to avoid red MC₄ and blue AP₈, encode AP₆ starts by the interval recurrence, and forbid red two-edge paths with both endpoints in F. For SAT, export the 25-vertex row masks and independently enumerate all 12,650 four-sets and 1,081,575 eight-sets. For UNSAT, retain and independently check a proof for every branch."
  }
}
