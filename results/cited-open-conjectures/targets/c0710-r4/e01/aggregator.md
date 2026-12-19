[
  {
    "idea": "Search all unit square classes for q=24D, with D>1 coprime to 6. Start with small squarefree products of primes at least 5, then try prime powers.",
    "why": "One search covers the primorial, prescribed-endpoint, factor-pair, elliptic-doubling, and fixed q=37043160 proposals. Small primes give the most root classes for the size of q. Each class can be settled for every length N, not just up to a cutoff.",
    "compute": "For each distinct unit square class s², sort its roots r_i in one period h=6D by CRT: take ±1 modulo 6 and ±s modulo each prime power exactly dividing D. Extend by r_(i+H)=r_i+h, where H is the number of roots per period. The first length containing m roots starting at r_i is L(i,m)=1+(r_(i+m-1)²-r_i²)/q. Only first-period starts matter: moving a block down by h shortens its squared span. The benchmark first reaches m at B(m)=1+(b_m²-1)/24, with b_m=3m-1-(m mod 2). For m=j+tH≥5, L(i,m)-B(m) is quadratic in t with positive leading coefficient 3(D-4^ω(D))/2, where ω counts distinct prime factors. Test the admissible integers nearest its vertex.",
    "progress_signal": "The first modulus, q=120, can be retired for unit starts. Its two period-30 root lists are (1,11,19,29) and (7,13,17,23). Substitution gives minima of L(i,j+4t)-B(j+4t) over both lists, all starts, and t≥1 of (1,2,3,1) for j=1,2,3,4. None wins. For another modulus, a negative gap gives N=B(m)-1 and a=r_i²: the benchmark has exactly m-1 squares, and the exact candidate count is the number of listed roots from r_i through isqrt(a+(N-1)q)."
  },
  {
    "idea": "Generate cheaply factored common differences from primitive triples of consecutive squares, then test all translates of each new residue class.",
    "why": "Three hits are guaranteed before any search. The odd-parameter family with v=2 and the Pell family with first square 1 are priority subsets, not separate searches. This generator avoids enumerating every unit class of a large modulus.",
    "compute": "For coprime u>v>0 of opposite parity, set s=|u²-2uv-v²| and q=4uv(u-v)(u+v)>24. The three roots are s, u²+v², and u²+2uv-v². To generate s=1 directly, take w+v√2=(1+√2)^t for t≥2 and u=w+v. Deduplicate (q,s² mod q), factor the displayed components of q, and apply the root-block test above with full period h=q. Splitting m modulo lcm(2,H) again gives exact quadratic inequalities.",
    "progress_signal": "The Pell seed t=2 gives q=840 and roots 1,29,41,71 in the first seven terms: four against four. A useful next result is either a strict negative length gap or an all-length exclusion for that class; another tie is not a counterexample."
  },
  {
    "idea": "Use elliptic curves to select classes with four planted square positions. Prioritize offsets {0,2,3,6}, which can produce steps outside the q=24D scan.",
    "why": "Four forced hits make these classes worth testing before arbitrary classes of comparable modulus. The quadratic-field and simultaneous-Pell versions give the same integer-square tests; a square only over an extension field contributes nothing.",
    "compute": "For (I,d)=((2,3,6),36), ((1,2,4),8), ((1,3,7),21), or ((1,2,5),10), use E: y²=∏_{i in I}(x+d/i) and P=(0,√∏_{i in I}(d/i)). Compute odd multiples S=mP by rational arithmetic. For I=(1,2,15), d=30, instead use S=(720,19950)+m(34,-336). Write x(S)/d=u/v in lowest terms, v>0, skipping undefined slopes and |u|≤1. Verify directly by integer square tests that v and every v+iu are squares. Test all translates of (q,a mod q)=(|u|,v mod |u|) by the same root-block test, skipping classes already settled.",
    "progress_signal": "For I=(2,3,6), m=3 gives (q,a)=(280,529), with exactly the roots 23,33,37,47 at N=7, tying the benchmark. This is a new modulus relative to the first search. In contrast, the familiar (120,49) elliptic seed needs no further length search."
  },
  {
    "idea": "Search the five-anchor deformation of the N=70 tie before attempting higher-genus rational-point computations.",
    "why": "It starts from an exact tie at a longer window, and the first three anchor tests are independent of k. Bounded numerator-denominator searches give exact candidate counts without needing a Jacobian rank or a complete list of rational points.",
    "compute": "Enumerate coprime positive b,c by increasing max(b,c). Set a=b², q=120c²; reject unless a+q and a+3q are squares. For k≥3 put h_±=(15k²±k)/2 and require a+qh_- and a+qh_+ to be squares. At N=h_++1 count square terms by integer square tests, or count CRT roots in [b,isqrt(a+qh_+)]. Compare with the number of positive integers coprime to 6 through isqrt(24N-23).",
    "progress_signal": "At k=3, b=c=1 gives exactly 13 versus 13. A different retained parameter is a counterexample only if its full-window count is strictly larger than the benchmark; the five anchors alone do not suffice."
  },
  {
    "idea": "As a lower-priority search, deform ten benchmark square positions simultaneously at a length just before the benchmark gains another square.",
    "why": "The target count is known exactly, but the ten constraints may select only the benchmark slope. Exact height-bounded filtering is cheaper than relying on a genus-four rational-point computation.",
    "compute": "For k≥6 put P_j^±=j(3j±1)/2 and N=P_k^+. For coprime w>v>0 take a=v², q=w²-v², skipping q=24a. Require squares at 0,1,2,P_k^- and at both P_j^± for j=k-3,k-2,k-1. Test each anchor with isqrt, then count every square in the retained window. The benchmark count is exactly 2k because its next root, 6k+1, occurs at the excluded index N.",
    "progress_signal": "The first target is at least 13 squares at N=57, not merely preservation of the ten anchors. A successful tuple (k,w,v) and its full list of square indices certify the excess. An unsuccessful bounded search excludes only the parameters tested."
  }
]
