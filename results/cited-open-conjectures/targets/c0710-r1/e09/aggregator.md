[
  {
    "idea": "Reduce a first counterexample at any length to a primitive maximal step divisible by 24.",
    "why": "No counterexample is established; the evidence favors equality. This is the cheapest reduction with the broadest reach. At N=57,70,77 the odd-step upper bounds are 11,12,12, and the bounds for 3∤q are 11,13,13, below the required 13,14,15. In particular, the five proposed odd-step quartets at 70 need not be solved.",
    "compute": "Set F(n)=(r+5)//6+(r+1)//6 with r=isqrt(24n−23). At the least failing N, split odd-step hits into index classes modulo 8 and 4, or, for 3∤q, into classes modulo 3 and 9. Check F(ceil(N/d))+F(ceil(N/e))≤F(N) for both pairs (d,e) and 53≤N≤1023, using [6] for the base range. For N≥1024 use F(ceil(N/d))≤sqrt(24N/d)/3+1, F(N)>sqrt(24N)/3−2, and 1/sqrt(d)+1/sqrt(e)<11/12. Normalize the roots and take the gcd G of their square differences; even G makes all roots odd, hence 8|G.",
    "progress_signal": "A verified reduction to 24|G at the first failing length, and to 120|G at 57 using the logged 5∤q exclusion. This is a restriction on a counterexample, not one."
  },
  {
    "idea": "Transfer the existing large-divisor pair test to the entire first surviving tier R(q)=512 at N=57.",
    "why": "There is a stronger split than taking the larger half of q/2. Write q=2^e P₁⋯P₇ with e≥3 and odd prime powers Pᵢ. Take complementary divisors D₁=2^(e−1)P₁P₂P₃ and D₂=2P₄P₅P₆P₇. Their product is q. Modulo either divisor the roots occupy at most 16 residues: modulo 2^(e−1) they are ±x₁, and modulo 2 they are all odd. Thus the larger D gives D²/q≥1, the range of the logged pair computation, even when R(D)>16.",
    "compute": "Check whether the logged 300,508 cases used R(D)≤16 only to obtain two disjoint pairs agreeing up to sign. If the case list is unavailable, regenerate the pair test. Put r=D²/q and F(h,k,r)=(h/k−kr)²/4. Distinct root sums imply root diameter L≥D/2, since otherwise both paired sums would be the same multiple of D. Then 2x_max≤L+56q/L≤D/2+112q/D, so k≤112. For disjoint pairs (0,h),(t,t+m) in [0,56] and 1≤k,l≤112, solve F(m,l,r)−F(h,k,r)=tr for rational r≥1. Test every containing window with anchor F(h,k,r) and step r, clearing denominators by square scaling.",
    "progress_signal": "Either 13 verified hits on one progression, or a cutoff-free exclusion of R(q)=512. The latter requires confirming pair-case coverage, not just quoting the old case count."
  },
  {
    "idea": "At N=70 with 5∤q, sieve the forced six-hit stride-five lane before joining it to two divisible-by-25 anchors.",
    "why": "The two unit lanes hold at most six hits each and the divisible-by-25 lane at most three. A win therefore needs six in one unit lane and at least two divisible anchors. Since Q(12)=5, the six selected lane indices have span 12 or 13, leaving only 825 translated masks. This merges the lane, secant, and elliptic-projection proposals into one common-slope test.",
    "compute": "For each mask H anchored at 0, write t=5q/x², so v₅(t)=1. For three nonzero offsets distinct and nonzero mod 5, try certified rank zero on Y²=∏(1+ht). Good reduction then eliminates the mask: torsion injects under reduction, and the rational points (0,±1) already occupy both possible reductions. For remaining masks place divisible anchors at i,i+25d, d=1 or 2. With root ratio A/B>1 and X=(A/B)², every selected offset k relative to i requires f_k(X)=25+k(X−1)/d to be a rational square. For triples use rank-zero torsion on Y²=∏f_k(X) or Z²=X∏f_k(X); where unresolved, an exact bounded search is 1≤B<A≤10000. Test all six factors, then all 70 terms with q=d(A²−B²), a=25d²B²−iq.",
    "progress_signal": "Report masks eliminated by proof separately from bounded misses. Only a single surviving (70,q,a) with at least 14 square indices beats the benchmark's 13."
  },
  {
    "idea": "Finish the proposed N=57 prime-core family with a short divisor scan, not a prime-power or CRT lattice search.",
    "why": "For q=MP, M=8 times the product of odd primes through 31 and P=p^e with p>31, take D=2·23·29·31·P. Since R(D)=16, the logged D≥q/D exclusion applies unless P<M/(2·23·29·31)²<470. Thus only primes P from 37 through 467 need testing; the four proposed steps ending in 37,41,43,47 are already included.",
    "compute": "For each remaining q, enumerate h=1,…,4: twelve successive gaps totaling at most 56 force one this short. Factor hq=UV with 0<U<V of the same parity, and set x=(V−U)/2. Square-test x²+nq once for h−56≤n≤56, then count every length-57 window containing 0,h. The same inexpensive fixed-step test covers the separate proposal q=120 times the first eight primes at least 101, without assigning primes to three root gaps.",
    "progress_signal": "A 13-hit window gives its exact start and step. An empty scan exhausts the stated MP family for every exponent, not merely for primes below an arbitrary cutoff."
  },
  {
    "idea": "At N=77, eliminate the unknown prime power algebraically for both proposed fixed cores.",
    "why": "Fifteen hits give fourteen successive gaps totaling at most 76. Some h≤6 repeats, since otherwise the total is at least 1+2+3+4+5+6+8·7=77. The repeated gaps need not be disjoint. This gives one finite computation for both families, independent of prime or root height.",
    "compute": "Use q=CP for C=120·7·11·13·17 and for C=120·7·11·13·17·19, with P a prime power coprime to C. For h≤6 enumerate A₁B₁=A₂B₂=hC. Primitivity puts all of P in one factor of each square difference, making its lower root |AᵢP−Bᵢ|/2. For start separation 1≤t≤76−h solve (A₂²−A₁²)P²−4tCP+B₂²−B₁²=0 exactly. Keep positive prime-power roots with integral lower roots; test every 77-term window containing 0,h,t,t+h.",
    "progress_signal": "Fifteen indexed squares beat 14. Otherwise an exhausted polynomial list excludes both primitive families without a cutoff on P."
  },
  {
    "idea": "Use rank-zero triples to exhaust fixed squareclasses across the forced five-in-19 blocks at N=57.",
    "why": "Fixing a step squareclass converts any one of the ten triples in a five-hit block into a possible finite certificate for the whole block. This reaches beyond the logged denominator and root-width searches without requiring a positive-rank curve to be solved.",
    "compute": "Start with squarefree d=1,30,510 and q=dv². Enumerate blocks I={0,i,j,k,l} of span at most 18, skipping logged forbidden placements. For each triple r,r+h,r+t use Y²=X(X+dh)(X+dt). On certified rank-zero curves enumerate rational torsion, require all three factors to be rational squares, and collect U=X−dr. Intersect the lists from solved triples. For U=(c/e)² test the entire block and every containing 57-term window with anchor c² and step de².",
    "progress_signal": "Count block–squareclass pairs exhausted for every v. A block with no certified finite projection remains open; 13 actual square hits give the counterexample."
  },
  {
    "idea": "Search unequal root sums at repeated short gaps by factoring at fixed numerator–denominator difference.",
    "why": "This tests a region not covered by the equal-root-sum exclusion. Its cost is controlled by a small explicit parameter c rather than by q, and it has a benchmark positive control.",
    "compute": "Use pairs (0,h),(n,n+h) with 1≤h≤5 and h<n≤56−h, skipping forbidden symmetric quartets. For 1≤c≤128 factor (nY−K)(nY+K)=h²c⁴(n²−h²), with K=2n²z+h²c². Recover z=st from positive factor pairs and require coprime s=t+c>t>0. Reduce W=(2n+Y/z)/((s/t)²−1)=A/B. Test anchor (A−hB)² and step 4AB in every containing 57-term window. The control (h,n,c)=(3,10,1) gives W=27/2, a translated and square-scaled benchmark.",
    "progress_signal": "Recover the control, then record distinct nonbenchmark slopes and their exact maxima. A miss excludes only the specified c range and pair placements."
  },
  {
    "idea": "Try a low-cost quartic interpolation from the aligned step-24 and step-120 progressions at N=70.",
    "why": "The translated progressions 121+24n and 121+120n share five square indices, 0,2,7,30,65. Interpolation can produce new rational slopes with four retained anchors. It is cheaper than a rank computation but does not force the ten additional hits needed.",
    "compute": "Set J={2,7,30,65}, F(t)=∏(1+jt), and use t=0,24/121,120/121. Interpolate a quadratic through every inequivalent choice of signed square roots of F at those three points. Extract the fourth rational root r of F−L² when it exists and is new. Check all four ratios (1+jr)/(1+2r) individually for rational squareness. Write r/(1+2r)=A/B and test B²+(n−2)AB in the seven windows starting at −4,…,2. A second finite round can use triples of distinct slopes from the first round.",
    "progress_signal": "Count distinct new slopes, not sign choices. Four anchors are only a construction; 14 exact hits in one window are required."
  },
  {
    "idea": "Force many primes into a four-anchor elliptic family, using modular sieves before expanding large multiples.",
    "why": "This merges the prescribed-prime deformation proposals. The explicit curve below avoids a projective group-law conversion and retains four actual hits. It ranks below the exhaustive branches because the required multiples can have very large height.",
    "compute": "On Y²=(X+10)(X+5)(X+2) take T=(0,10), S={7,11,13,17,19,23,29,31,37}, and M=lcm(2,ord(T mod p) for p in S). Start with n=1+kM, 1≤k≤32. Sieve at auxiliary good primes, discarding a candidate only if every containing window has fewer than 13 possible square residues; skip reductions at poles. For survivors write X(nT)/10=A/B in lowest terms, require 120|A and A≠0, and verify B is square and indices 0,1,2,5 are hits in B+jA. Test all starts −51,…,0.",
    "progress_signal": "The calibration X(3T)=240 recovers slope 24. A modular survivor is not evidence of a win until exact integer square tests return 13 indices."
  },
  {
    "idea": "As a lower-priority construction, impose one rational Gaussian rotation on quartets with different index sums at N=57.",
    "why": "Different index sums avoid repeating the excluded common-mean-angle construction. Each placement gives a finite rational-root test, but no argument forces a winning mask to contain this rotation.",
    "compute": "Enumerate distinct sums s₁,s₂ and differences dᵢ,eᵢ with the corresponding indices (sᵢ±dᵢ)/2,(sᵢ±eᵢ)/2 in [0,56]. Put Δ=s₁−s₂, B=1−c² and Aᵢ=dᵢ²+eᵢ²−2cdᵢeᵢ. Find rational roots |c|<1 of (A₁−A₂+Δ²B)²−4Δ²BA₁. Recover z=(A₁−A₂+Δ²B)/(2ΔB)−s₁=u/v. At an anchor j with K=u+2vj>0, set a=Ku and q=2vK. Test every proposed anchor and all 57 terms on that same progression.",
    "progress_signal": "Deduplicate by normalized slope and report only verified hit counts. An empty search excludes this construction, not unrestricted N=57."
  }
]
