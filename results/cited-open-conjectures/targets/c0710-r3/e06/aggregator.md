[
  {
    "idea": "Exhaust the primitive family q=120120P by reconstructing P from nearby roots.",
    "why": "This gives a finite search without a height cutoff. It does not revisit the excluded set S: the cofactor is chosen, not asserted to be necessary. No qualifying counterexample is currently known.",
    "compute": "Put M=120120. For odd prime powers P coprime to M, at least half the roots agree modulo P. Three in that class have consecutive index gaps d,e with d+e≤18 for (m,N)=(13,57), or ≤41 for (24,210). Enumerate k|Md and l|Me. Recover P=(Me/l−Md/k)/(k+l) and x=(Md/k−kP)/2; keep positive integral solutions with admissible P and gcd(x,MP)=1. Test every N-term window containing the roots x,x+kP,x+(k+l)P. At N=57 extend to P with two or three distinct prime factors: among 13 roots two agree modulo P, so their difference is 2kP. Enumerate k²P≤14M and index gap δ≤56, recovering x=Mδ/(4k)−kP.",
    "progress_signal": "Prioritize MP>116400000 for discovery. A completed enumeration excludes the stated family at the tested N. For every search below, a win requires explicit N,a,q and indexed integer roots checked against a+iq; the benchmark counts at N=57,100,210,222 are respectively 12,16,23,24."
  },
  {
    "idea": "Unify the short-triple searches into one conic sieve with a provable modulus-coverage bound.",
    "why": "Every 13-hit window contains a triple at offsets 0,i,j with j≤9. A second pass through j≤16 costs more but turns a parameter-height cutoff into an exact exclusion for a whole range of q.",
    "compute": "Enumerate coprime reduced root increments 0<u<v≤V. For 0<i<j set D=ju−iv, X=iv²−ju²; require D,X>0. Take A=X² and q=4Duv(v−u). The seed roots are X,X+2Du,X+2Dv. Intersect square-residue masks, including zero, on each window [s,s+56] with j−56≤s≤0; test survivors by integer square root. For a specific surviving pattern, require p|q whenever its offsets occupy more than (p+1)/2 residues modulo an odd prime p. Start with j≤9,V=1000; use all j≤16 for certified coverage.",
    "progress_signal": "The control (i,j,u,v)=(1,2,3,5) gives A=49,q=120. Of six disjoint two-gap blocks, at least four have index span ≤16; their root spans total at most √(56q). Thus a completed second pass covers every possible winner with q≤floor(16V²/56), reaching 306783378 at V=32768. Report the last completed V, not the planned ceiling."
  },
  {
    "idea": "Search forced repeated gaps and equal-sum rectangles, prioritizing 25 hits in 222 terms.",
    "why": "Rank 25 lies beyond the reported four-hit slope scan. At (m,N)=(13,57),(17,100),(25,222), an adjacent gap d must repeat with d≤5,7,11 respectively; otherwise the gaps sum to at least N. Each target also forces a four-distinct-hit rectangle: without one, at most m−2 positive differences can repeat, yet m(m−1)/2>N−1+m−2.",
    "compute": "For the repeated gap, enumerate d≤h≤N−1−d and coprime 1≤v<u≤512. Put D=d(u²−v²), B=2huv; require D²+B²=L². Reduce (B+L)/D=P/R and require Pv>Ru. Then A=d²(Pv−Ru)², q=4dPRuv gives hits at 0,d,h,h+d; allow h=d as a three-hit seed. Test every containing window. For a complementary square-first pass, enumerate representations of C=2∏p^e, p in {5,13,17,29,37,41,53}, e in {0,1,2}. From two representations sort four distinct squares s0<s1<s2<s3 and set G=gcd(s1−s0,s2−s0). Test A=k²s0,q=kG for every k≥1 with k(s3−s0)/G<N, again allowing interior placements.",
    "progress_signal": "C=1802 gives 11²+41²=29²+31² and G=120. Deduplicate scaled seeds and record the best verified count per target. The gap and rectangle necessities are unconditional; a negative bounded parameter or circle search is not."
  },
  {
    "idea": "Use both elliptic quotients of recurring symmetric six-hit shapes, testing certified rank zero first.",
    "why": "One rank-zero quotient can settle every slope for a shape, regardless of q. Apply the 24 reported cuts for T to the actual survivor family first, then prioritize shapes by remaining placements covered, not by pre-overlap counts.",
    "compute": "Normalize the six offsets to (c±d)/2 for d in {d1,d2,c}. With z=c+2a/q, U=z² and Z=1/U, use Y²=∏(U−d²) and V²=∏(1−d²Z). If either quotient has certified rank zero, enumerate all its rational torsion points. Retain rational z>c, reduce 2/(z−c)=u/v, and test the six individual terms at A=v²,q=uv before scanning window starts c−56 through 0. For the known shape (d1,d2,c)=(3,17,25), a bounded alternative is kP plus rational 2-torsion for 1≤k≤64 on the first quotient, with P=((325/12)²,125·253·323/12³).",
    "progress_signal": "The known point recovers a translate and square scaling of the benchmark, not a win. Report either a complete slope list with its rank certificate and exact window counts, or explicitly label the multiple search incomplete."
  },
  {
    "idea": "Sieve deep odd multiples on both four-hit elliptic seeds from q=120.",
    "why": "This preserves four genuine squares while exploring slopes beyond the earlier bounded generation. Modular tests on the multiplier are cheap compared with constructing large rational coordinates.",
    "compute": "Use E1: y²=(x+8)(x+4)(x+2), B1=(0,8), λ=x/8; and E2: y²=(x+21)(x+7)(x+3), B2=(0,21), λ=x/21. For odd multiples kB with 1≤k≤2049, intersect masks of offsets n where 1+nλ is square modulo good primes 5≤p≤47 not dividing the slope denominator constant. Include zero; impose no restriction at reduction to infinity. Require at least 13 common offsets in one 57-term window or 25 in one 222-term window containing the seed. Only then compute positive λ=u/v exactly and test v²+nuv throughout that window.",
    "progress_signal": "At k=3 the controls are λ=120/49 and λ=120 respectively. Record how many multipliers survive the common-index sieve and their exact counts; a modular survivor or a recovered near miss is not a counterexample."
  },
  {
    "idea": "Join two six-hit blocks on their shared progression parameter when neither block is individually excluded.",
    "why": "In a surviving normalized 13-set, write the first six hits as A, the seventh as h and the last six as d+B with min(B)=0. One block spans at most 27, and realizability requires the two rational parameters to differ by exactly d. This targets incompatibilities missed by single-shape cuts.",
    "compute": "Cache information for recurring blocks T on y²=∏(t+i), i in T. At common good primes form conservative projected residue sets D_T(p); reject a pairing if D_A(p) and D_B(p)−d are disjoint. Translation fixes infinity: remove that residue only with a certificate excluding admissible finite rational parameters in every disk above it. Prefer forced primes and certified Jacobian rank below two for disk computations. Join any complete rational lists exactly via t_B=t_A+d. For a surviving positive t_A=r/s, test all 57 terms with a=r²,q=rs.",
    "progress_signal": "Report newly excluded post-cut survivors with a specific incompatible prime, disk certificate or complete-list comparison. An incomplete rational list can produce a candidate but cannot exclude a pairing."
  },
  {
    "idea": "Reconstruct rank-25 moduli from four nearby root offsets by a gcd and linear congruences.",
    "why": "This is independent of elliptic generators and prescribed cofactors, but cubic offset enumeration makes it a lower-priority search. Eight disjoint three-gap blocks guarantee one four-root block of root span d3 satisfying 64d3²≤221q.",
    "compute": "Enumerate 0<d1<d2<d3≤H. Set G=gcd over i<j of di·dj·(dj−di). Every candidate q divides G, by eliminating 2x between q|di(2x+di) and q|dj(2x+dj). Enumerate divisors satisfying 221q≥64d3². Solve all three linear congruences for x≥0 with 2xd3+d3²≤221q. With w=(2xd3+d3²)/q, test each 222-term window starting at x²+sq for w−221≤s≤0. For primitive q>1536 apply the log's necessary filter of at least 25 roots of unity modulo q.",
    "progress_signal": "Track completed d3 and distinct moduli beyond the reported sweep. A complete pass through H covers all winning q≤floor(64H²/221) at this target; individual larger divisors tested do not extend that contiguous bound."
  }
]
