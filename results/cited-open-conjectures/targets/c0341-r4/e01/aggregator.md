[
  {
    "idea": "Search complementary-path bipyramids first; include single-path subdivisions in the same solver. Start with rim size m=4 and increase m.",
    "why": "Both hubs constrain every rim sector. Replacing an edge by paths of lengths 2s and 2k+3−2s forces its endpoint overlap into an interval of width just one, yet each LP bag needs only 32 variables.",
    "compute": "Use palette mass 2k+1 and vertex mass k. In bags {p,q,v₀,vᵢ,vᵢ₊₁}, match full overlap distributions and impose k−s ≤ z ≤ k+1−s on the endpoint overlap z. For a single path keep only its corresponding inequality. Check odd girth by parity-lift shortest paths. For fixed m and paired paths, both the coloring projection and the odd-cycle inequalities are polyhedral in (k,s).",
    "progress_signal": "An admissible integer tuple outside the coloring projection, with rational Farkas multipliers, certifies failure at every denominator. Conversely, testing each violated projection facet by integer feasibility can rule out an entire rim size without a cutoff on k."
  },
  {
    "idea": "Test diagonal-overlap imbalance in twisted doubles of icosahedral and cuboctahedral square caps.",
    "why": "A single scalar decides whether two identical caps glue. Complementary routes give the strongest local constraints; single-route icosahedral caps and the undoubled icosahedron retaining a unit square reuse the same computation.",
    "compute": "At palette mass 2k+1 and vertex mass k, use the 7·2⁸=1792 membership patterns respecting the unit rim. A length-2s path requires k−z≤s; a length-(2s+1) path requires z≤s. Compute the attainable interval of D=z₀₂−z₁₃. The twist negates D, and the two diagonal overlaps determine the full rim distribution, so the double is feasible exactly when the interval contains zero. For the undoubled core restore the missing edge constraint instead of imposing D=0.",
    "progress_signal": "After verifying odd girth on the actual graph, a rational bound min D>0 or max D<0 certifies the double; infeasibility of the cap alone also suffices. An asymmetric coloring is not evidence unless the entire interval misses zero."
  },
  {
    "idea": "Search capped four-column tubes with variable path lengths, prioritizing the parity-defect tubes before unrestricted lengths.",
    "why": "The parity-defect subfamily misses the ordinary-girth hypothesis by exactly one and has only three path lengths. The same solver covers either diagonal orientation, fixed central cubes, hub caps, and quarter-turned square-annulus doubles.",
    "compute": "Check weighted odd girth in the parity lift. For each pair of successive rings use at most 256 membership-pattern masses, matching the full four-vertex marginal at each seam. At the target impose k−z≤s on length 2s and z≤s on length 2s+1. For the defect tubes start at d=2, h=9, k=3; for fixed edge choices project onto d with k=2d−1.",
    "progress_signal": "An excluded even d≥2 with h>4d and a rational infeasibility certificate is a hit. For unrestricted tubes retain the complete length vector and odd-girth distance, not just the lengths of facial cycles."
  },
  {
    "idea": "Test square-port chains for persistent boundary drift: start with selectively subdivided square cylinders, then use decorated cube-mesh patches as blocks or end caps.",
    "why": "A single small LP can decide every repetition count for a free-ended chain. Skip the supplied two-band seed: in cyclic order its rings accept the 2-of-5 palettes (12,34,12,34), (12,13,12,34), (12,45,12,45). Both end profiles have identical opposite palettes, so they glue under any quarter-turn after relabeling.",
    "compute": "At coverage 2/5 form the convex relation R of input and rotated output laws on the seven square masks. If R is nonempty, minimize δ=||u−v||₁ over R. A zero gives a repeatable profile; otherwise averaging the transitions of any feasible n-block chain gives δ≤2/n. For unequal end caps L and R, test the full composition L Bⁿ R rather than assuming a stationary middle profile meets the caps.",
    "progress_signal": "Positive rational δ gives the explicit failing length floor(2/δ)+1 for free ends. For a hit publish the masks, length, odd girth, and integer weights satisfying 5·MWIS<2·total weight."
  },
  {
    "idea": "Sweep the capped two-hub rings with two diagonal switches, starting at t=2, m=11.",
    "why": "This is a low-cost parameter search: the switch locations are prescribed, the odd girth is 4t+1, and each fixed circumference admits a test of all allowed t rather than separate searches over edge masks.",
    "compute": "Keep both hubs, the first rim pair, and two consecutive rim pairs in each bag. Match the subset marginals and impose the even- or odd-path overlap inequalities with palette 4t−1 and vertex mass 2t−1. For each parity of t the right-hand sides are affine, so project the rational LP onto t.",
    "progress_signal": "An excluded integer t≥2 of the chosen parity with m odd and m>4t+1 gives an explicit graph. Retain the violated projected inequality and its rational LP multipliers; an interval covering all admissible t eliminates that m."
  },
  {
    "idea": "Test alternating-fan hexagonal collars by minimizing the palette union at the three exterior neighbors.",
    "why": "The exterior vertex detects a three-set obstruction that pairwise overlap tests can miss. Its extension threshold is exact, and each annulus has only 18² joint mask variables regardless of path length.",
    "compute": "Use palette mass 2k+1 and vertex mass k. Match the 18-state profiles across rings, enforce the path overlap inequalities on each joint table, and minimize the outer mass U on masks meeting {0,2,4}. The exterior vertex extends exactly when U≤k+1. Filter lengths by weighted odd girth on the full skeleton, including the exterior vertex.",
    "progress_signal": "A rational lower bound U>k+1, or a Farkas contradiction for the disk itself, certifies an eligible tuple. A single boundary coloring with large union does not."
  },
  {
    "idea": "Iterate boundary-profile polygons for the recursive 19-prism disks at k=2.",
    "why": "The 22 child faces constrain one parent coloring simultaneously. This tests whether branching amplifies a restriction too weak to obstruct a linear chain, without constructing the exponentially large graph.",
    "compute": "Normalize vertex mass to 2 and palette mass to 5. Represent a square by its two opposite-pair overlap deficits x,y, initially x,y≥0 and x+y≤1. On one tile constrain each child face to the preceding polygon, swapping coordinates for its twist; project onto the outer square. The quarter-turned double is feasible exactly when the resulting polygon meets x=y.",
    "progress_signal": "A polygon disjoint from the diagonal gives a finite depth, offset and twist mask to certify by rational projection. Exact stabilization at a polygon meeting the diagonal rules out every greater depth for that fixed rule."
  },
  {
    "idea": "Enumerate periodically split six-row cylinders with the 64-state column transfer.",
    "why": "This is the cheapest periodic weighted-independent-set search: the interface is always six bits, and the local perimeter test rejects bad templates before optimization.",
    "compute": "Require circumference pm≥7, no cell perimeter 5, and both 4 and 7 present. Average dual weights over period rotations. For each column maximize newly selected weight conditional on incoming and outgoing horizontal port masks; the largest diagonal entry A of the m-th max-plus period power is the exact MWIS. Optimize the 12p nonnegative period weights by rational LP.",
    "progress_signal": "Publish a template, m, and integer weights with 5A<2m·sum(w). A feasible 5/2 coloring of a smaller cyclic quotient also rules out all its covers by pullback."
  },
  {
    "idea": "Unify periodic grid-hole searches by scoring endpoint pairs. Prioritize perimeter-12 holes with unit diagonals, including the pinwheel templates, over punctured 2-by-2 cells.",
    "why": "A unit diagonal forbids joint selection entirely; a length-(2k−1) diameter only bounds endpoint overlap by k−1. Many small-hole motifs have an immediate coloring: when the circumference is divisible by 2k+1, average the standard cycle palettes pulled back by x+y and x−y modulo 2k+1. Every diameter then has overlap k−1.",
    "compute": "On the surviving grid core track vertex and marked-pair inclusion masses. Impose zero joint mass for unit diagonals, or at most k−1 for the long diameters in palette mass 2k+1. Optimize over the orbit-averaged marginal polytope by a signed-weight column transfer retaining at most five previous columns. Check odd girth on the completed cylinder.",
    "progress_signal": "A rational separating inequality verified by the closed-cylinder transfer certifies infeasibility for the explicit motif and repetition count. For unit diagonals at k=2, integer weights with 5·MWIS<2·total weight suffice."
  },
  {
    "idea": "Test truncation-and-contraction square–heptagon cylinders, first the fixed five-ring paired-face family, then the variable-height center-heptagon blocks.",
    "why": "The five-ring family has fixed width and just one free odd repetition count. Its failure to map to C₇ motivates the search but is not a fractional certificate.",
    "compute": "Average vertex weights over the three-column or four-column period, respectively. Treat contracted ports as one selection decision and count their weight once. Compute MWIS A by the largest diagonal entry of the max-plus period power; optimize orbit weights with exact independent-set separation.",
    "progress_signal": "Require the repetition count, construction variant, verified odd girth 7, and integer orbit weights with 2W>5A for total weight W. Equality does not count."
  },
  {
    "idea": "Search periodic hexagonal cylinders with matching edges expanded into ladders, after the narrower transfer searches.",
    "why": "Ladders tune odd girth while preserving squares and maximum degree three. The cost is the matching-template search and a wider interface, not the ladder length itself.",
    "compute": "For each allowed interior matching and k, use ladders of length 2k−3 and verify odd girth 2k+3. Conditional on the four port bits, score each ladder by a three-state rung recurrence. Combine these scores in a period transfer, close the cylinder by max-plus powering, and optimize rotation-averaged nonnegative vertex weights exactly.",
    "progress_signal": "Publish k, dimensions, matching, repetition count, and integer weights whose recomputed MWIS A satisfies (2k+1)A<kW. No proposed matching comes with that strict certificate."
  }
]
