[
  {
    "idea": "Reduce P, with at most a factor 4 loss in the constant, to regular graphs.",
    "why": "Delete vertices of degree greater than 2d. At least n/2 vertices remain, and their induced graph has maximum degree at most D = floor(2d), where d ≤ D ≤ 2d. It suffices to make this graph D-regular without increasing its independence ratio.",
    "compute": "Formalize one doubling step on Bool × V: take two copies and match the two copies of each vertex whose degree is below D. A vertex of degree k now has degree min(D,k+1). Every mixed edge lies in no triangle, so CliqueFree r is preserved for r ≥ 3. Restricting an independent set to each copy bounds the new indepNum by twice the old one.",
    "progress_signal": "Iterating D times gives an exactly D-regular graph. A regular-case constant c then gives c/4 in the original statement, since log D ≥ log d. The first independently checkable Lean target is the doubling lemma; r ≤ 2 is vacuous under d ≥ 2."
  },
  {
    "idea": "Use a uniform random independent set to prove the logarithmic bound for graphs with bipartite neighborhoods, then isolate the missing estimate for r = 4.",
    "why": "Condition on the independent set I outside the closed neighborhood of v. If H is the graph on the m still-available neighbors and Z is its number of independent sets, exactly one completion uses v and Z omit it. Thus small Z makes v likely, while large conditional independent sets contribute occupied neighbors.",
    "compute": "First prove a finite counting lemma: for bipartite H and a uniform independent set J of H, E|J| ≥ m/16. One side has size at least m/2, so Z ≥ 2^(m/2); Jensen gives 4^(-E|J|) ≤ E[4^(-|J|)] ≤ (5/4)^m / 2^(m/2) ≤ 4^(-m/16). Split at m = (log₂ D)/2 and sum the local scores D·Pr(v ∈ I) + E|I ∩ N(v)| over vertices.",
    "progress_signal": "The split gives each score at least (log D)/64, and their sum on a D-regular graph is exactly 2D·E|I|. This targets an explicit regular-case constant 1/128 and settles the r = 3 instance after regularization. For r = 4 the available graph H is only triangle-free, not necessarily bipartite; the open step is to control its contribution on average over the conditioning."
  },
  {
    "idea": "Test not-P at fixed r = 4 by overlaying random partitions into copies of a K₄-free block B, using its independence polynomial to certify thresholds.",
    "why": "Use L independently relabeled layers, each consisting of n/b disjoint blocks of size b. For fixed B and L, the vertex-block incidence graph has only O(1) expected cycles of length 4 or 6. Deleting a vertex from each such cycle costs o(n) vertices with high probability and forces every triangle, hence every K₄, into one block. Deletion cannot increase indepNum, and average degree tends to D = L·d(B).",
    "compute": "If Q is the independence polynomial of B, the expected number of independent s-sets before deletion is exactly binom(n,s)^(1-L) · ([z^s] Q(z)^(n/b))^L. Bound the coefficient by Q(t)^(n/b)/t^s. Calibrate with B a 5-cycle plus a universal vertex, Q = 1+6z+5z², L = 2, t = 24, and s/n = 13/40.",
    "progress_signal": "For that calibration the negative exponential rate reduces to the Lean-checkable integer inequality 3025^40 · 13^39 · 27^81 < 24^78 · 40^120. This certifies a threshold below the single-layer ratio 1/3. To refute P rather than merely improve a constant, growing blocks and layer counts must certify thresholds x with xD/log D tending to zero."
  }
]
