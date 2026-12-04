[
  {
    "idea": "Upgrade the 19-adic certificate to exclude S={0,1,12,22,51,53} itself.",
    "why": "This has the clearest path to a stronger all-height result. The only admissible finite residue disk already contains a rational branch point; no seventh hit or second Mordell–Weil sieve is needed. It would strengthen the evidence for equality, not supply a counterexample.",
    "compute": "Independently verify the Jacobian rank bound ≤1 and the annihilator (x+u)dx/y. Only u mod 19 is needed: the reported normalized traces give u=−9·4/17=18 mod 19. Enumerating all translates of S mod 19 leaves only x=4, the disk of (−53,0). There x+u=3 mod 19, and the differential is also nonvanishing at both infinities. Each disk therefore contains only its known rational point. The finite point fails the original square test because 53/52 is not a rational square.",
    "progress_signal": "A verified descent and first-order integral certificate forbids every affine copy of S. Measure distinct newly excluded masks against the regenerated pools, including masks with fewer than ten benchmark hits."
  },
  {
    "idea": "Search N=70 and 77 using a repeated gap that every winner must have.",
    "why": "This directly searches for a counterexample without prescribing any benchmark hits. If no gap d≤6 repeats, the 13 gaps needed at N=70 span at least 21+7·7=70; the 14 needed at N=77 span at least 21+8·7=77. Both exceed the available span.",
    "compute": "For q=2^α·3^β·∏P, 0≤α≤6, 0≤β≤3, with P any five primes from 5 through 43, factor dq=uv for each d=1,…,6. Same-parity factors u≤v give roots (v−u)/2 and (v+u)/2. Bucket the smaller root square as c+kq by (d,c). For two starts k<k′ in a bucket, score every window starting at c+jq with k′+d−(N−1)≤j≤k. Complement this fixed-step search by taking coprime root increments u>v, initially u≤1000, and pair-start distance d≤k≤N−1−d. Require W²=(2kuv)²+d²(u²−v²)². Put z=(2kuv+W)/(d(u²−v²)); if zv≥u, square-scale a=(zv−u)²/4 and q=zuv/d to integers and score every window containing both pairs.",
    "progress_signal": "List (N,a,q) and 14 distinct index–root pairs at N=70 or 15 at N=77; the benchmarks are 13 and 14. A null fixed-step run excludes every translate for exactly 22,176 steps at each length. The increment cutoff has no force outside its box."
  },
  {
    "idea": "Sieve masks by projecting hit pairs to four squares in arithmetic progression.",
    "why": "This gives an unconditional obstruction using only integer arithmetic. For pairs (15,21),(7,30),(3,35),(0,39), the sums are 36,37,38,39 and the products are 315,210,105,0. If all eight indices hit, the four term-products are squares in progression with difference q(a−105q). Fermat's four-squares theorem forces a=105q, but the terms at 3 and 0 then have nonsquare ratio 36/35.",
    "compute": "Enumerate nonvertical lines ij=A(i+j)+B through pair points from [0,56]. On each line the term-products equal a²+Bq²+q(a+Aq)(i+j). Find four pair sums in arithmetic progression, or a certified forbidden pattern of sums. Test the exceptional slope a/q=−A on the original indices before excluding their union.",
    "progress_signal": "An exact forbidden index set plus a count of previously surviving masks containing it. Use the eight-index example as a control, not as evidence of new coverage until overlaps are measured."
  },
  {
    "idea": "Transport certified sextuple point lists by reciprocal reindexing.",
    "why": "This can turn one completed genus-two calculation into several all-height tests without another descent. It is the point list that transports, not the original square-pattern exclusion.",
    "compute": "For a finite nonbranch point (c,w) on y²=∏(x+s), normalize t_s=D/(c+s)+E to primitive integer indices. Transport finite x≠c by Z=D/(x−c)−E; the old infinities give Z=−E and must be retained. As a control, S={0,1,3,4,10,13}, c=2, w=180, D=60, E=−4 gives {0,1,6,8,16,26}. For each placement j=h+g t_s in [0,56], reduce gZ−h=A/B with B>0. Take the squarefree part d of a positive required term A+Bj and test all 57 terms of (a,q)=(dA,dB), including zero.",
    "progress_signal": "Thirteen verified hits at N=57 certify a win. Otherwise a placement is excluded only if the source list is certified complete and every transported finite ratio fails to give a winner containing the required hits."
  },
  {
    "idea": "Search every rational Gaussian rotation of the two equal-sum pairs from the step-120 tie.",
    "why": "The seed 91²+1²=89²+19² supplies four anchors. Their two signed index differences make the rotation search finite without a multiplier-height cutoff or a large divisor search.",
    "compute": "For seed legs (x_j,y_j), put A_j=x_j²−y_j² and B_j=2x_jy_j. For signed nonzero index gaps d,e in [−69,69], solve (eA₁−dA₂)(u²−v²)−2(eB₁−dB₂)uv=0 for projective rational (u:v). The two seed rows are independent, so each quadratic has at most two solutions. Rotate by u+iv, recover q from the first squared-leg difference divided by d, and require q>0 and all four squares to have integral index differences and span ≤69. Try every containing window, clearing rational denominators by square scaling. Repeat for conjugate orientations and then for pairs from the four representations of 1105.",
    "progress_signal": "The identity rotation recovers the step-120 tie. Fourteen listed hits certify a win; a null result exhausts the specified rotations and orientations, not all equal-sum constructions."
  },
  {
    "idea": "Generate new circle norms and recover steps from their representations.",
    "why": "Unlike a common rotation, this allows independent choices of conjugate factors. Requiring only one complementary pair also leaves room for the other hits to come from outside the circle.",
    "compute": "Start with norms 650·∏P for subsets of at most six split primes ≤97 other than 5 and 13, and 2·325^u·1261^v for u,v≥1, u+v≤10. Enumerate representations x²+y² by Gaussian factorization. For each x<y and each divisor j≤69 of y²−x², take q=(y²−x²)/j and score starts x²−hq for 0≤h≤69−j. For the square-center variant use norms 2R², R=25·∏P with at most five split primes in [13,97]; plant R² and a symmetric pair by taking q=(R²−x²)/j for divisors j≤34 and center indices j through 69−j. Deduplicate identical progressions.",
    "progress_signal": "R=25 must recover the benchmark with 625 at index 26. Count all nonnegative squares by integer square root; only a list of at least 14 hits at N=70 beats the benchmark."
  },
  {
    "idea": "Add the two tie-producing seeds on their shared four-hit elliptic curve.",
    "why": "This preserves the anchors {0,2,7,51} without fixing the step to either 24 or 120 times a square. It is a bounded witness search, cheaper than determining the full Mordell–Weil group.",
    "compute": "On 2z_j²=jz₂²−(j−2)z₀² for j=7,51, use origin (1:1:1:1) and seeds P=(1:7:13:35), Q=(11:19:31:79). Try relative sign choices and mP+nQ for |m|,|n|≤20. Clear projective denominators, take a=4z₀² and q=2(z₂²−z₀²), and discard q=0. For N=70,77 score all starts a+hq with 52−N≤h≤0, exactly the windows containing the anchors.",
    "progress_signal": "A new point matters only if its integer progression has 14 hits at N=70 or 15 at N=77. An empty coefficient box is not an all-height exclusion."
  },
  {
    "idea": "Test four symmetric hit pairs together on a genus-two quotient.",
    "why": "For S={0,1,3,8,46,51,53,54}, the eight residues are distinct mod 11, too many for zero plus one quadratic-character class. The symmetry sends every possible realization to a single infinity disk, although a new rank calculation is required.",
    "compute": "Set U=(a/q+27)². The paired hits make U−729, U−676, U−576 and U−361 rational squares. Use W²=U(U−729)(U−676)(U−576)(U−361), whose roots are distinct mod 11. Run split 2-descent. If the rank bound is ≤1, certify an annihilator (b+cU)dU/W with c an 11-adic unit. It is nonvanishing at the unique infinity, so that disk contains no other rational point.",
    "progress_signal": "A verified rank bound and unit coefficient exclude the eight anchors at all heights. Count only new surviving masks removed; a failed rank or unit test is inconclusive."
  },
  {
    "idea": "Test whether eight benchmark hits force the benchmark ratio on a genus-three curve.",
    "why": "This targets rigidity rather than impossibility: the finite disks already contain benchmark points. Genus three allows rank two, but the descent and logarithms cost more than the lower-genus tests.",
    "compute": "For S={0,1,2,5,7,15,26,40} use y²=∏(x+i). Modulo 17 the sole admissible finite translate is x=5, and the two points at x=1/24 occupy its two disks. Certify rank ≤2 and seek an annihilator (A+Bx+Dx²)dx/y with D(A+5B+25D) nonzero mod 17. This isolates both benchmark points and both infinities. If successful, repeat with the residue-preserving replacements 0→51, 1→35 or 5→22, using a fresh certificate for each shape.",
    "progress_signal": "A successful certificate forces x=1/24 in the base shape. Rescore that ratio at every affine placement before removing a mask: the base placement gives 12 hits at N=57, not a counterexample."
  }
]
