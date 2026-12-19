[
  {
    "idea": "Start in Z/22 with the two three-full-row, three-marked-point blocks. In Z/11 × Z/k take D=(A×Z/k)∪(C×{0}), with (A,C)=({0,1,3},{2,4,6}) or ({0,1,2},{4,5,6}). Start at k=2; then test cyclic lifts with fiber size r.",
    "why": "One small, unrestricted computation tests two distinct nine-point complements at an uncovered order. The same witness graph handles every lift at fixed k. Neither seed is a counterexample yet.",
    "compute": "Record each projected row as empty, a labeled singleton, or a star occupying at least two columns. A signature with s singletons and j stars weighs (2^r−1)^s·(2^(rk)−1−k(2^r−1))^j. Enumerate signatures inside quotient blocks, deduplicate, sum by exact witness mask, and maximize pairwise-intersecting mask weight. For either A, three stars fix the full-row placement. Counting the remaining holes by a block and a full row with at most one occupied column bounds the nonprincipal ratio by 2^(−3r)+33k²/2^(r(k−1)). Thus only k<14 coprime to 11 and r<8 need testing.",
    "progress_signal": "At either seed, 513 holes win; generally the threshold is strictly above 2^(r(3k+3)). For a win, expand maximal signatures to actual holes, give a common block for every pair including diagonals, and count distinct subholes."
  },
  {
    "idea": "Run one nine-point cyclic-fiber census for the 4+3+2, 3+2+2+2, and 3+3+2+1 patterns. Start with the eight-point half-turn overlaps in Z/32 and Z/30.",
    "why": "These seeds combine unusually large overlaps with at least three witnesses. The two 4+3+2 proposals need one implementation, but their missing-point phases should not be identified without checking equivalence.",
    "compute": "In Z/(4m), take H=⟨m⟩ and D=H∪(1+(H∖{e}))∪(a+{0,2m}), testing e=0,3m and starting at (m,a,e)=(8,4,0). In Z/(3m), take H=⟨m⟩ and append either {1,1+m,a,a+m,b+m,b+2m} or (1+H)∪{a,a+m,b}; start at (m,a,b)=(10,5,6) and (10,3,7), respectively. Normalize a singleton hole to 0, deduplicate all subholes of D−u for u∈D, and weight each full mask W(X)={t:X⊆D+t} by multiplicity. There are at most 4,608 pool entries before deduplication. Cache by labeled triple-sum equalities, which determine both coordinate coincidences and mask intersections.",
    "progress_signal": "A minimum-mask-size-at-least-three anchor pool above 512 merits a conflict matching, then exact weighted clique if needed. Only a compatible downset of at least 513 distinct holes wins; an oversized pool does not."
  },
  {
    "idea": "Resolve the 5+3+1 collision cases: D=({0}×Z/5)∪({a}×{0,1,2})∪{(1,0)} in Z/q × Z/5, with gcd(q,5)=1.",
    "why": "This has an unusually short path to a family-wide answer. When the six ordered differences of {0,1,a} are distinct, a multicolumn hole fixes its horizontal placement. The minimum-mask-size-at-least-three bounds are then 249 holes with a multicolumn member and 218 without one, both below 512.",
    "compute": "For 6≤q≤18 enumerate the difference collisions directly. For q>18 solve only (q,a)=(22,11),(22,12),(22,21),(22,2),(21,11), using the singleton-normalized weighted mask graph. These represent 2a=0, 2(a−1)=0, a=−1, a=2, and 2a=1 modulo q. The graph needs only relations i+ja=0 with |i|,|j|≤3; two independent such relations would force q≤18.",
    "progress_signal": "At (22,11), {0,11}×{0,1} has four witnesses, so it survives the two-witness exclusion. A certified 513 wins; upper bounds of 512 on all collision tables settle the entire pattern."
  },
  {
    "idea": "Test three unequal, separated runs: D=I_(k+2)∪(s+I_(k+1))∪(2s+I_k), where I_j={0,…,j−1} and each intervening gap is at least k+2. Start at (n,s,k)=(27,9,2).",
    "why": "The seed has a six-point anchor {0,1,9,10,18,19} with exactly three witnesses. Unlike a generic nine-point search, this one has an exact compression that remains useful as k grows.",
    "compute": "In each singleton-normalized block record the first and last occupied point of each run. A covering block cannot meet a source run in two separated pieces, so replacing occupied points by their spans preserves every witness. Assign each profile to its first containing block; a span of length l≥2 contributes multiplicity 2^(l−2), and an empty or singleton span contributes 1. Merge by mask and solve weighted clique. For fixed k, reuse solutions for identical congruence tables c+bs=0 mod n with |c|≤3(k+1), |b|≤6.",
    "progress_signal": "A weight above 2^(3k+3) wins. The maximal selected spans are explicit holes, so their pair witnesses and distinct-subhole count can be checked without relying on the optimizer."
  },
  {
    "idea": "Compare the homometric pair D={0,1,q}±{0,2,a} in Z/(2q), starting with (q,a)=(13,5).",
    "why": "Both signs have identical cyclic pair overlaps, but the same hole {0,2,5} has witness mask {0,13,25} for the plus sign and {4} for the minus sign. This is a cheap test of higher-order information that an autocorrelation-based census would miss.",
    "compute": "For odd q≥13 and 5≤a≤q−2, run the singleton-normalized nine-point solver separately for each sign. One pool per block shape suffices; there is no need for 511 separate clique solves. Cache by labeled triple-sum equality pattern, not autocorrelation.",
    "progress_signal": "Recover the two stated masks first. Rank subsequent parameters by their largest minimum-mask-size-at-least-three pool; report a counterexample only for an exact compatible count above 512."
  },
  {
    "idea": "Search unrestricted families for the four-row Fano rectangle D=({0,1,a}×Z/7)∪({a+1}×{0,1,3}) in Z/q × Z/7. Start at (q,a)=(11,4).",
    "why": "This starts at a nonprincipal tie of 2^24 holes: use three rows freely and at most one point on the fourth. It tests all ways of beating that tie, not just trades from it. The logged restricted Fano-row optimum does not cover this block.",
    "compute": "In the 24 singleton-normalized blocks, encode a row by empty, a specified singleton, a specified Fano line containing its pair or triple, or a subset fitting no line. Their multiplicities are respectively 1, 1, 4 per line, and 92. These states determine the full mask. Deduplicate row profiles before summing their product weights by mask, and solve once per collision table i+ja=0 mod q with |i|,|j|≤3.",
    "progress_signal": "Recover 16,777,216 from the known tie. A strictly larger clique weight, decoded into maximal holes and pair witnesses, would be an unrestricted counterexample."
  },
  {
    "idea": "Merge the two-branch local-majority trades into one weighted min-cut search. Test row supports R={0,1,3,4,6,7} shifted by 3 in Z/13, R={0,1,3,4,6} shifted by 1 in Z/11, and R={0,1,3,4,6,8,10} shifted by 1 in Z/13.",
    "why": "Each branch already ties the principal count, and a third row shift can rescue cross-pairs. A single cut optimizes all whole-profile trades simultaneously, including shared losses; testing generators individually would not.",
    "compute": "Use D=(R×Z/q)∖{(p,0)} with punctured row p=7,6,0 respectively and odd coprime q starting at 3,5,5. Each branch caps its punctured row at (q−1)/2. Keep the common profiles once. On the exclusive sides, join two profiles by a conflict unless some shift t contains their combined support in R+t and their upper row counts at p+t sum to less than q. Rowwise maximum unions are simultaneously attainable. Use bins empty, small, large, full with weights 1,2^(q−1)−1,2^(q−1)−1,1; refine shared rows to exact binomial counts for the finer trade. Subtract the minimum weighted cover from the total distinct weight.",
    "progress_signal": "A cut wins exactly when its weight is less than one branch's exclusive weight. A saturating conflict matching rules out every trade at that profile resolution, not unrestricted families for the block."
  },
  {
    "idea": "Test cyclic Singer lines and their one-point switches together, restricted to q=4,5. Use L={0,1,4,14,16} in Z/21 and L={0,1,3,8,12,18} in Z/31, with B=L or B=(L∖{a})∪{b}.",
    "why": "Here the line is B, not D. The incidence bounds already rule out q≥7 for both versions. Start with q=4, where an exact star histogram needs only 65,536 supersets; the q=5 switch a=0,b=10 is a concrete case surviving the coarse incidence bound.",
    "compute": "Deduplicate switches by affine equivalence. Enumerate supersets of B and histogram their exact contained-translate masks. Rotate the histogram to recover all nonempty masks, copying each multiplicity once per distinct mask rather than adding duplicate rotations. For each minimum mask size m≥3, screen anchor pools against 2^(q²) before matching or branching.",
    "progress_signal": "A surviving clique must exceed 65,536 at q=4 or 33,554,432 at q=5. For a selected mask P, the union of the translates indexed by P is its explicit minimal set; common mask bits certify the generator pairs."
  },
  {
    "idea": "Inflate the seven-row Fano block with full rows 0,1,3 and thin rows {0,k},{k,2k},{0} at indices 2,4,5 in Z/7 × Z/(3k). Start at k=2.",
    "why": "One 21-shift base graph decides this restricted construction for every admissible k. Inflation changes the relative weight of holes with one, two, or three full rows without requiring any new clique edges.",
    "compute": "Compress a row inside {0,k,2k} to its three-point profile; map any other row to the full profile. Enumerate subholes of the 21 base blocks. A profile with j full rows weighs z^j for z=2^(3k)−7. Sum by base witness mask and enumerate maximal clique polynomials P, of degree at most three. Compare P(z) with 32(z+7)^3 by exact integer polynomial sign intervals at k≥2 with 7∤k.",
    "progress_signal": "A positive difference at an admissible k identifies both a parameter and a clique. Expand its maximal full rows and lift each common shift (a,b) to (a,kb); equality is only a tie."
  },
  {
    "idea": "Perturb the parity/Fano tie in Z/14 × Z/k. Use ordinary column H={0,2,…,12} and exceptional column E=(1+H)∪{0,2,6}, starting at k=5 coprime to 14.",
    "why": "There is a nonprincipal tie of 2^(7k+3) holes, and placing the exception outside the two marked columns gives genuine additional witnesses. The proposed whole-profile graph is independent of k.",
    "compute": "Record exact columns A,C at 0,1 and the union U of all remaining columns. Its largest hole repeats U in every remaining column; its weight is x^|U| for x=2^(k−2)−1. Compute masks of these largest holes with separately tagged exceptional positions 0, 1, and elsewhere. Merge equal masks by adding monomials. Compare clique weights with 2^17(1+x)^7 for admissible k<39 and k=39; the latter decides the tail because the coefficient absolute-sum bound for each difference is below 2^36.",
    "progress_signal": "A positive polynomial difference at a tested k yields explicit maximal holes and tagged pair witnesses. Merely finding an edge that uses an unmarked exceptional column is not a gain."
  },
  {
    "idea": "Test punctured Singer pullbacks B=π⁻¹(L)∖{0}, starting with π:Z/39→Z/13 and L={0,1,3,9}.",
    "why": "The seed survives the two-residue counting screen. Unlike a generic 39-point search, its exact unrestricted histogram can be built by enumerating only holes that admit two distinct witness residues, then recovering the single-residue weights by subtraction.",
    "compute": "For v=q²+q+1 and fiber size m, skip parameters with binom(v,2)(m+1)²≤2^(mq). For each pair of witness residues, enumerate allowed fiber states: empty, an individually labeled singleton, or heavy with weight 2^m−m−1. Off the two Singer lines only v−2q−1 fibers are free. Compute the full mask and assign each such profile to its first residue pair. For each residue r, the gross count with its punctured fiber empty, or with any specified singleton there, is separately H=2^(mq²); subtract the corresponding multi-residue mass to obtain exact single-residue mask weights. Solve the resulting weighted clique.",
    "progress_signal": "At the seed there are at most 16·5^6 profile assignments per residue pair before deduplication. A clique strictly above 2H=2^28 wins; a large multi-residue mass alone does not."
  },
  {
    "idea": "Use one cyclic-transition counting engine for two restricted witness templates: seven lifted Fano shifts in Z/7 × Z/h, and ten shifts {0,1}×Z/5 in Z/m × Z/5.",
    "why": "Both admit cheap exact scoring of a proposed perturbation, but neither optimizes unrestricted families. Start from their known ties: the Fano template with constant lifts and columns Z/7, (Z/7)∖{0,1,3}, then empty; and m=7 with B={0,1,2,4}×Z/5 for the ten-shift rule.",
    "compute": "Record counts of adjacent column pairs. For each measured shift subset, sum its column-union sizes over those transitions. For the Fano template, take the upsets generated by the seven line unions: reject immediately if their individual sizes sum to at most the benchmark, otherwise count their union by 127-term inclusion–exclusion. For ten shifts, use the 1,024 union sizes and superset Möbius inversion with the strict-majority binomial tail. Sum all profile weights above size five and the larger weight from each complementary five-pair. Search only balanced transition tables with connected nonzero support.",
    "progress_signal": "A positive integer excess over 2^(n−|B|) is decisive. Recover the actual columns by an Euler circuit; intersecting Fano lines or intersecting selected ten-shift profiles then supply the pair witnesses."
  }
]
