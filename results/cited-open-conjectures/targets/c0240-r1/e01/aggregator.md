[
  {
    "idea": "Compute the exact optimum for small complements D, starting with D={0,1,2,5,6} modulo 13 and D={0,1,2,3,6,9} modulo 19. Then vary D as {0,1,2,r,r+1}, {0,1,2,s,2s,3s}, or {0,±1,±t,±(t−1)}, keeping the indicated sizes 5, 6, or 7. Set B=G∖D.",
    "why": "This searches every family for each B, not just a construction near equality. Both starting complements satisfy D−D=G, so all singleton omissions are mutually compatible. Search the seven-point pattern before lifting it: for a full-fiber lift of height h, projection onto each of h quotient rows gives a valid base family, so the lifted optimum is at most the base optimum to the hth power.",
    "compute": "Translate one nonempty omission to contain 0. Every omission then belongs to V=⋃_{d∈D} P(D−d), where P denotes the power set. Join X,Y when X∪Y⊆D+u for some u. For nonempty X∪Y, fix a point x in it and try only u∈x−D. Maximum clique is the exact optimum, on at most 160, 384, or 896 vertices. Parameter sweeps can reuse graphs: vertex identifications and edge tests depend only on zero congruences involving at most three differences from D−D.",
    "progress_signal": "A clique of 33, 65, or 129 omissions, respectively, is a counterexample; output its masks and a containing shift for each pair. A clique upper bound of 32, 64, or 128 settles that B in favor of equality."
  },
  {
    "idea": "Search the seven Fano-line branches in one pass, covering both three-interval complements with arbitrary offsets and unequal-block deformations of B.",
    "why": "This is the cheapest deformation of a verified non-star tie. Put V=Z/7, L_i=i+{0,1,3}, choose offsets t_j, and admit S when it contains B+t_j for every j on some L_i. Any two lines share a witness. At n=7m, t_j=jm, D=G∖B={0,−m,−3m}, the family has exactly eight members, equal to 2^|D|; this is not a counterexample.",
    "compute": "Write f(I)=2^|⋂_{j∈I}(D+t_j)|. Grouping inclusion–exclusion by unions of Fano lines gives N=Σ_i f(L_i)−Σ_{u<v}f(V∖{u,v})+3Σ_u f(V∖{u})−6f(V). These are only 36 endpoint sweeps. For the block version use seven cyclic blocks, let B occupy a prefix of each, and take t_j to be the block starts. Skip any tuple with every f(L_i)≤2^(|D|−3).",
    "progress_signal": "Report endpoints, offsets, and the 36 integer terms if N>2^|D|. The same calculation must return exactly 8 on the displayed seed."
  },
  {
    "idea": "Optimize additions to a fixed star by one bipartite matching, combining singleton additions and thickened Singer exceptions.",
    "why": "The relevant quantity is how many star members several additions lose together. For D−D=G, use exceptional omissions E={{x}:x∉D}. More generally take a Singer difference basis D₀ in Z/n, a unit-step progression R of length r≤⌊log₂ n⌋, and D=D₀+R. Use as E all subsets of translates of R that are not subsets of D. Any two exceptions fit in one translate of D because their progression starts fit in one translate of D₀.",
    "compute": "Join e∈E to Q⊆D if no translate of D contains e∪Q. For X⊆E retain the star omissions outside its neighborhood and add X: the exact size is 2^|D|+|X|−|N(X)|. Enumerate incompatible Q downward from D, pruning compatible nodes. Discard an exception once |E| distinct neighbors are found: no deficient X can contain it. On the remaining left vertices L the maximum gain is |L| minus maximum matching size. Here |E|≤n·2^r for the thickened search.",
    "progress_signal": "A Hall-deficient X and its full neighborhood give the explicit family and exact excess. For D={0,1,3} modulo 7, the four singleton additions have four common lost star members: gain zero."
  },
  {
    "idea": "Compute the unrestricted weighted witness-mask optimum for Singer lines, beginning with B={0,1,3,9} modulo 13, then the Singer lines for q=4,5.",
    "why": "Members are compatible exactly when their masks of contained lines intersect; no score threshold is needed. If r≥2 is the minimum witness count, counting a line from a minimum mask and a second line gives |F|≤r(v−1)2^(q²−q)/(r−1), v=q²+q+1. This rules out q≥7; r=1 forces a star.",
    "compute": "Enumerate distinct nonempty line unions U. In descending size compute w(U)=2^(v−|U|)−Σ_{V⊋U}w(V) over line unions. Join U,V if their intersection contains a line. Maximum clique weight is the exact optimum. At q=3 one can instead enumerate supersets of two lines and group by witness mask, since a strict winner cannot have a one-witness member.",
    "progress_signal": "Output a clique of weight greater than 2^(q²), with one shared line per pair. The analogous Paley threshold sweep can be dropped: for p=4h−1 the pair bound r(p−1)2^h/(r−1) excludes p≥23 and p=19 with r≥3. For r=2 at p=11,19 each of two branches has at most p−1+Σ_{j>h} binom(2h,j) members, at most half a star. At p=11 three witnesses force size at least 9, giving at most 3·22−2=64 members after correcting for the full set; four witnesses force size at least 10 because every nine-point set contains exactly three translates."
  },
  {
    "idea": "Search all omissions of at most r points in a sliding window of width w≤n/2, against a complement D made of at most three cyclic intervals.",
    "why": "Cardinality is known before any compatibility work. Unlike a family of fixed-length intervals, these families include partial windows: two omissions can fit together in D even if their full windows cannot. Start with 1<r<w; the singleton layer alone cannot win because D−D=G implies 1+n≤|D|(|D|−1)+2≤2^|D|.",
    "compute": "Reject unless N=1+nΣ_{j=0}^{r−1}binom(w−1,j)>2^|D|; each nonempty omission is counted from its unique first point after the long gap. For every r-point P⊆{0,…,w−1} with min P=0 form T_P=⋂_{p∈P}(D−p). Check T_Q−T_P=G for every shape pair, by merging difference intervals. Smaller omissions extend to r points in their windows.",
    "progress_signal": "The tuple (n,w,r,D), strict integer count, and full difference coverage for every shape pair certify a win. One missing displacement rejects the tuple."
  },
  {
    "idea": "Complete a seven-block Fano orbit with the compatible part of a fixed star, rather than counting only its seven branches.",
    "why": "This can admit members outside all seven orbit branches. In G=Z/(7m) put H=m(Z/7), K={0,m,3m}∪{s} with 0≤s<m, A=B+K, and W=H∪(H+s). Allow one interval of B per block of length m. The orbit blocks A+h share translates pairwise; an added star member must supply a witness for each block separately.",
    "compute": "Put P_h={w∈W:B+w⊆A+h}. On a witness mask Y⊆W let g(Y)=1 if K+h⊆Y for some h∈H, or if 0∈Y and Y meets every P_h. Compute c_T=Σ_{Y⊆T}(−1)^(|T|−|Y|)g(Y). The exact family size is N=Σ_{T⊆W}c_T·2^(7m−|B+T|), with at most 2^14 terms and interval unions for the exponents.",
    "progress_signal": "Seek N>2^(7m−|B|). At s=0 and B=H∖{0,−m,−3m} the density is exactly 8/128; a second coset matters only if its newly compatible star members outweigh the enlarged orbit blocks."
  },
  {
    "idea": "Search the two opposite-satellite orbit constructions together as a finite container problem.",
    "why": "Both use complements of subsets of translates of two shapes A,C. In the first, A=I∪{s}, C=−(I∪{t}), I=[0,k), 2k≤s,t<n/2. In the second, n=mq, m,q≥3, A=mI∪{1}, C=−mI∪{ma−1}, 2≤k≤(q+1)/2. Both searches can be restricted to n≤241.",
    "compute": "Deduplicate all translated submasks to get N. Seek a container D of size d≤⌊log₂(N−1)⌋. For T_J={x:J+x⊆D}, require T_A−T_A=T_C−T_C=T_A−T_C=G. These are exact Boolean constraints on D. In both versions A has a disjoint translate, so d≥2(k+1), and singleton pairs give n≤d(d−1)+1. Counting core-only and satellite submasks gives N<(5n/4)2^(k+1); hence a win requires 2^(d/2)<5[d(d−1)+1]/4, forcing d≤16.",
    "progress_signal": "A satisfying D, the three full difference tables, and N>2^d certify B=G∖D. An exhaustive negative search within the finite bounds settles both templates."
  },
  {
    "idea": "Beyond Fano incidence, assign an independent witnessing shift to each pair of generators. Search up to seven generators for B made of at most four intervals, or up to thirteen for two-interval B.",
    "why": "This loses no candidate with that generator budget: select a witness from each pairwise intersection, then shrink each generator to the union of its incident witnesses. The upward closure can only grow. Search the quotient itself first; a full-fiber lift cannot win unless the same base generator family already wins.",
    "compute": "For r generators choose t_ij=t_ji and set M_i=⋃_{j≠i}(B+t_ij). Compute N=Σ_{∅≠J⊆[r]}(−1)^(|J|+1)2^(n−|⋃_{i∈J}M_i|) by endpoint merging: 127 terms at r=7, at most 8191 at r=13. Reject when the sum of individual branch sizes does not beat the star. The main cost is searching the edge labels, not evaluating a tuple.",
    "progress_signal": "A pattern B, edge-label table, and N>2^(n−|B|) are sufficient. Prioritize labels not already covered by the 36-term Fano search."
  },
  {
    "idea": "Use a cyclic transfer matrix for one-gap targets B=[0,a)∪[a+1,a+b+1), testing the separated-omission and regional-budget majority families.",
    "why": "Both proposals have the same exact bad-pair test. Color the two omission sets 1 and 2 and use 0 elsewhere. Overlaps can be assigned to either color because the omission constraints are downward closed. A bad pair is precisely an allowed cyclic word avoiding 0^a c 0^b for every symbol c.",
    "compute": "For spacing d and cap r, count members by N=1+Σ_{j=1}^{min(r,⌊n/d⌋)}(n/j)binom(n−dj+j−1,j−1). For a window of length m with outside cap s and total cap r, use N=Σ_{j=0}^s binom(n−m,j)Σ_{i=0}^{r−j}binom(m,i). Reject first on cardinality. Track forbidden-word prefixes and, when needed, the last occurrence distance of each color; use truncated polynomial weights for each color's budgets. The trace of the length-n transition product counts cyclic bad pairs within budget.",
    "progress_signal": "A zero bad-pair count together with N>2^(n−a−b) certifies the parameters. A positive admissible coefficient rejects them without enumerating family members."
  },
  {
    "idea": "Search horizontal translation orbits with full and singleton fibers, using fiber profiles instead of enumerating subsets of the product group.",
    "why": "In cyclic Q×V with coprime orders m,v, take A⊆E⊆Q, 0∉K⊆Q, and D⊊V with D−D=V. Maximal omissions fill fibers over A and choose one point per fiber over E∖A, up to translation. The target complement is (K×V)∪({0}×D). Only one fiber ever needs a vertical witness.",
    "compute": "For every z∈Q require an s with A∪(A+z)⊆K+s and E∪(E+z)⊆(K∪{0})+s. Then enumerate disjoint fiber supports M,N carrying respectively at least two holes and exactly one hole. Count each profile admitting a t with M⊆A+t and M∪N⊆E+t exactly once, with weight (2^v−v−1)^|M| v^|N|. Generating profiles from the m translates takes at most m·3^|E| candidates before deduplication.",
    "progress_signal": "The horizontal witnesses and a profile sum strictly greater than 2^(v|K|+|D|) certify a counterexample. The one-fiber Fano seed gives equality only."
  }
]
