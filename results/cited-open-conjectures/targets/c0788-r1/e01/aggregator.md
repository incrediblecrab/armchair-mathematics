[
  {
    "idea": "Start with six punctured-square lifts at odd n=3m, m≥3. Take six disjoint packets {(a_i+3t,h_i): 0≤t<m}, then delete one point. Modulo 3 the packet labels form a square with multiplicities 2,2,1,1. Include both adjacent and opposite doubled corners and the proposed sheared square.",
    "why": "This merges the repeated six-packet proposals. No three whole packets sum to zero. Five small linear tests suffice, independently of m; neither a lattice-point count nor a Fourier sum is needed.",
    "compute": "Bound the damaged packet count by m−1 and the other counts by m. For each intact packet j, require 0<k_j<m, Σk_i=3m, Σa_i k_i=0 mod 3 and Σh_i k_i=0 mod 3m. These tests are exact: a partial intact packet supplies every horizontal correction in 3C_n, and the length equation precludes splitting only the damaged packet.",
    "progress_signal": "Five infeasibilities at one explicit tuple certify a counterexample. A feasible profile at m₀ also rejects lifts at multiples m of m₀ with the same labels and heights modulo 3m₀: scale every count by m/m₀. No supplied tuple has a negative certificate. For any hit below, an independent exact check is [T^n X^0 Y^0]∏_{(x,y)∈A}(1+T X^x Y^y)=0 with X^n=Y^n=1."
  },
  {
    "idea": "Test five stride-two fibers at n=2m. Start at n=8 with two full fibers (starts and heights (0,0),(1,2h), 2h≠0,m) and three odd-height fibers of lengths in [m/2,m) totaling 2m+1. Also test m=p odd prime with lengths (p−r,p−r,p−r,p−r,4r+1), 1≤r≤(p−1)/4, the four long fibers in distinct parity classes and all heights distinct modulo p.",
    "why": "These are two versions of the same inexpensive near-extremal search. In the first, the union of the two full fibers is already a projected n-selection whose unique horizontal lift fails.",
    "compute": "For starts c_i and heights y_i, impose 0≤k_i≤L_i, Σk_i=n, Σy_i k_i=0 mod n and D=Σc_i k_i even. Put T=Σ binom(k_i,2), W=Σk_i(L_i−k_i). A profile lifts exactly when (−D/2−T mod m), taken in [0,m), is ≤W: the attainable index sums fill [T,T+W].",
    "progress_signal": "First look for a projected profile with W≥m−1; it rejects every start tuple with the same parities. After the proposed interior tests, at most 2,048 endpoint profiles remain in the even-m case and 256 in the prime case. No passing profile is the exact certificate."
  },
  {
    "idea": "Lift the even two-row example from C_4². At n=4m, m≥2, use the eight full fibers {(i+4t,h_ij): 0≤t<m}, where 0≤i<4, j∈{0,1}, h_ij=j mod 4, and adjoin one outside point (u,v).",
    "why": "The unperturbed heights give the two full rows. Varying the heights preserves the obstruction to using four whole fibers, while a partial fiber makes the remaining test linear.",
    "compute": "For singleton use e=0,1 and each designated partial fiber, test 0≤k_ij≤m, strict bounds on that fiber, Σk_ij+e=n, Σi k_ij+eu=0 mod 4 and Σh_ij k_ij+ev=0 mod n. A partial fiber realizes its entire horizontal residue class. Without one, length forces four whole fibers; height forces one base row, whose horizontal label sum is 6, not 0 modulo 4.",
    "progress_signal": "Run the eight e=0 tests before enumerating singletons: one witness eliminates every extension of that core. Otherwise compute the forbidden (u mod 4,v) classes with e=1; any uncovered outside point certifies failure."
  },
  {
    "idea": "Mix two half-rows and three third-rows at n=6m, m≥2. Use full fibers of strides d=(2,2,3,3,3), starts a_i and distinct heights y_i, then adjoin (u,v) at a new height. Require y₁+y₂ odd and y₃+y₄+y₅ nonzero modulo 3.",
    "why": "The height conditions exclude every whole-fiber solution. Unlike equal-stride searches, splitting fibers of both strides immediately removes every horizontal obstruction.",
    "compute": "Classify each k_i as zero, full (L_i=n/d_i), or partial, and fix singleton use e. Impose Σk_i+e=n and Σy_i k_i+ev=0 mod n. With P the nonempty set of partial fibers, the remaining exact condition is Σa_i k_i+Σ_full d_i binom(L_i,2)+eu=0 mod gcd(d_i:i∈P). Thus one six-bit mask covers all u modulo 6.",
    "progress_signal": "An unmarked bit certifies a counterexample. A concrete prune: at n=12 and y=(0,1,2,3,5), counts (2,3,2,4,1) have length 12, height sum 24 and partial strides 2 and 3. They reject every choice of starts and singleton for those heights."
  },
  {
    "idea": "Search four CRT-height rows at n=PQ, P=3^a, Q=5^b, starting at n=15. At height iQ+jP, i,j∈{0,1}, place {(c_ij+d_ij t,iQ+jP): 0≤t<L_ij}, with lengths below n, within their stride periods, and totaling 2n−1.",
    "why": "Only four row counts are needed. The two primary height projections independently determine their margins, so most count profiles need never be generated.",
    "compute": "Write k₁₀+k₁₁=Pα and k₀₁+k₁₁=Qβ. These are exactly the height conditions; α,β,k₁₁ and Σk=n determine all counts. For each bounded profile, take integer s_i in [binom(k_i,2), binom(k_i,2)+k_i(L_i−k_i)] and test Σ(c_i k_i+d_i s_i)=0 mod n. Every index sum in each interval is attained.",
    "progress_signal": "Enumerate margins before starts. A profile containing a unit-stride row of width at least n−1 rejects all starts for those lengths and strides. If no profile passes the exact congruence, the four rows themselves are the certificate object."
  },
  {
    "idea": "Test odd inverse-pair constructions together: take three centered progressions of odd lengths totaling n, or four horizontal stride-three progressions at n=3m with lengths in [(m+1)/2,m] totaling n. Require the progressions and their negatives pairwise disjoint; delete one negative point.",
    "why": "The puncture location does not affect the answer. An n-point zero sum is equivalent to an odd signed zero sum on the n pairs: reverse signs to avoid the puncture, then pad with unused complete pairs.",
    "compute": "Write each progression as p_i+jv_i, 0≤j<L_i. For net sign count s∈[−L,L], put K=L+s, J=binom(L,2), F=floor((K−1)²/4). The signed index sum t attains every integer in [F−J,(L−1)K−F−J]: shifting signs by one gives slots of capacity two. Test Σs_i odd and Σ(s_i p_i+t_i v_i)=0 in C_n² using these exact intervals.",
    "progress_signal": "Infeasibility rules out every odd signed relation and certifies the punctured set. Start with three progressions, where only three net counts are needed; for the four horizontal progressions, an interval covering C_m removes the index search for that progression."
  },
  {
    "idea": "Only after the full-packet search, truncate the odd n=3m fibers. Start with seven stride-three progressions totaling 6m−1: either all lengths ≥ceil(2m/3), or the 3,2,2 layout over independent tagged colors with color totals 2,2,1 modulo 3. Then try eight balanced double-corner packets or the three-color Davenport lifts with up to twelve runs.",
    "why": "These proposals differ in their projected obstructions, but all have the same exact lift test. Seven runs are cheaper to search; more runs introduce more height and offset choices. The CRT runs with gcd(m,6)=1 also fit after a unit horizontal rescaling.",
    "compute": "For disjoint runs (a_i+3j,h_i) of lengths L_i, impose bounded counts, Σk_i=n and Σh_i k_i=0 mod n. Set B=Σ(a_i k_i+3 binom(k_i,2)) and W=Σk_i(L_i−k_i). A profile works exactly when 3 divides B and (−B/3 mod m)≤W. For independent tagged colors, require each color total divisible by 3. The test can also use an integer q with B≤nq≤B+3W and 3|B.",
    "progress_signal": "Search projected profiles before offsets. Any profile with W≥m−1 and 3|B rejects every offset choice in those residue classes. Only projected profiles of smaller width need individual lift checks; zero passing profiles certifies the specified union."
  },
  {
    "idea": "Test four tilted, punctured half-rows at n=2m with 1<d<m dividing m. Use distinct parity representatives b_i and directions v_i=(2,2s_i), d|s_i; take b_i+t v_i for 1≤t<m and add five distinct points outside the four full strands.",
    "why": "Independent tilts preserve a common projection modulo (2,2d) without forcing four parallel rows. The cost is the search over five outliers, which can be separated from the strand computation.",
    "compute": "For each outlier subset D, impose Σk_i=2m−|D| and Σ(k_i b_i+t_i v_i)=−Σ_{q∈D}q modulo 2m. Here 0≤k_i<m and t_i ranges over the entire integer interval [k_i(k_i+1)/2, k_i(2m−k_i−1)/2]. This is exact for indices 1 through m−1, including empty and full selections.",
    "progress_signal": "Cache the strand sum supports for the six required lengths before trying outliers. A zero at length 2m rejects every extension; otherwise an explicit five-point extension for which all 32 membership tests fail certifies a counterexample."
  },
  {
    "idea": "Merge the even equal-sum pair searches. Use the three reflected progressions at n=3L with L even, or the CRT twisted pairs at n=6L with L odd. In both, there are n disjoint pairs {p,z−p} with common sum z and one new point w.",
    "why": "Both constructions obstruct the selection of n/2 complete pairs. The same signed-profile test handles either order of z without dividing a group coordinate by two.",
    "compute": "Group first endpoints into progressions p_i+jv_i. Use the exact signed intervals from the odd inverse-pair test for (s_i,t_i). For singleton use e=0,1 require S=Σs_i congruent to n−e modulo 2 and Σ(s_i p_i+t_i v_i)+((n−e−S)/2)z+ew=0. The coefficient is an integer: it counts negative singleton endpoints plus padding pairs. Parity guarantees enough unused pairs for padding.",
    "progress_signal": "Test e=0 once per core. If it fails, compute which outside singleton positions pass e=1; an uncovered position certifies failure. The three-progression reflected version has fewer signed counts than the six-class CRT version."
  },
  {
    "idea": "Try four intervals of paired columns at n=4m, m even, starting at n=8. Column im+j contains heights a_i+s_i j and a_i+s_i j+2m for 0≤j<m. Fix a₀=s₀=0 and add (0,c), 1≤c<2m.",
    "why": "Here the two points in a column have fixed difference, not fixed sum. Taking one per column fails horizontally, but the mixed selections have an exact interval test with no sign model.",
    "compute": "Let q_i,r_i count upper and lower selections independently and k_i=q_i+r_i, with 0≤q_i,r_i≤m. Their combined index sum t_i fills [H_i,k_i(m−1)−H_i], H_i=binom(q_i,2)+binom(r_i,2). Test Σk_i+e=n, Σ(im k_i+t_i)=0 mod n and ec+Σ(a_i k_i+s_i t_i+2m q_i)=0 mod n for e=0,1.",
    "progress_signal": "For each core lacking an e=0 witness, collect the forbidden c residues from e=1 profiles satisfying length and horizontal sum. A missing allowed c gives the explicit singleton and certificate."
  },
  {
    "idea": "Screen six mixed-order rows at n=6m, m even. Choose u=1±m coprime to 6. At height cd for c∈{1,u}, d∈{1,2,3}, use horizontal progression d(a+bt) with length within its period and at most floor(4n/5); require total length 2n+1.",
    "why": "The element orders give a short exact height filter. This is cheaper than an unrestricted six-row search, though starts, strides and lengths still vary separately.",
    "compute": "Put N_d=k_{1,d}+k_{u,d}, B=Σd k_{u,d}, and ε=(u−1)/m. For bounded counts totaling n, height vanishes exactly when N₂+2N₃=jm and j+εB=0 mod 6. It suffices to try 0≤j≤10 since N₃≤2n/3. For each surviving profile test Σd(a k+b s)=0 mod n with each row's index sum s in [binom(k,2),binom(k,2)+k(L−k)].",
    "progress_signal": "Reject a length-and-stride pattern across all starts if a height-feasible profile already has full horizontal support. Infeasibility for every j at one complete tuple is an exact negative certificate."
  },
  {
    "idea": "Last, test three disjoint atoms at even n=3b+1, b≥3 odd. Set S=d binom(b+1,2)+e binom(b,2), take rows (jd,1) for 0≤j≤b and (3S+je,2) for 0≤j<b, and unite three independently chosen invertible images. Enforce the proposed order bounds and disjointness.",
    "why": "Each atom sums to zero but no nonempty proper part does, since its positive heights total exactly n. An n-selection must therefore split at least two atoms. This restriction is exact, but independent orientations make the parameter search comparatively expensive.",
    "compute": "For each of the six image progressions p_i+jv_i use 0≤k_i≤L_i and binom(k_i,2)≤t_i≤binom(k_i,2)+k_i(L_i−k_i). Test Σk_i=n and Σ(k_i p_i+t_i v_i)=0 in C_n². These bounds describe every attainable index sum, not a relaxation.",
    "progress_signal": "Normalize the first invertible image to the identity before enumerating the other two. An explicit disjoint triple with the six-progression system infeasible certifies a counterexample; atomhood alone does not."
  }
]
