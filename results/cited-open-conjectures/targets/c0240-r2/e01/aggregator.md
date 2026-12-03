[
  {
    "idea": "Search exhaustively over small complements D, starting with D={0,1,2,3,10,11} in Z/31. Then test the 4+2 and 4+3 block variants and the parity progression D={0,2,4,6,1,1+2a,1+4a} in Z/(2m). In each case B=G∖D.",
    "why": "This searches every possible family for each B, not just a construction near equality. The graph size depends on |D| rather than |G|. Test the unlifted 4+3 case first: for a downward-closed collection of hole masks, acceptance on full fibres of height h implies acceptance on each of h independent layers, so a lifted violation already implies an unlifted one.",
    "compute": "Translate a nonempty hole set to contain 0. Every other hole set must then belong to V=⋃_{d∈D} P(D−d), where P is the power set. Join X,Y when X∪Y fits in a translate of D; choosing z∈X∪Y leaves only shifts z−d to test. Find a maximum clique on at most 384 vertices for |D|=6 or 896 for |D|=7.",
    "progress_signal": "A list of 65 mutually compatible masks for the six-point case, or 129 for a seven-point case, is a directly checkable counterexample. A certified clique upper bound of 64 or 128 settles that B in the other direction."
  },
  {
    "idea": "Merge the seven-generator Fano perturbations into one search. Put Q={0,1,3} in Z/7, L_i=i−Q, C=G∖B, and H_i=⋂_{j∈L_i}(C+t_j). Allow every hole set contained in some H_i.",
    "why": "Every two Fano lines share a label, which supplies the witnessing translate. This includes the interval, point-star, seven-block and cyclic-word versions; restricting to uniform generators can only shrink the family. The seed G=Z/7, C=Q, t_j=j gives H_i={i} and exactly 8 members, a tie.",
    "compute": "Write w(J)=|⋂_{j∈J}(C+t_j)|. Grouped inclusion–exclusion gives N=Σ_i 2^{w(L_i)}−Σ_{|J|=5}2^{w(J)}+3Σ_{|J|=6}2^{w(J)}−6·2^{w(Z/7)}. These are only 36 intersection counts per tuple. For consecutive shifts and arbitrary cyclic words, it suffices to test simple cycles of the six-bit prefix/suffix graph, of length at most 64: splitting a closed walk into cycles makes N at most the product of the cycle counts, while |C| adds.",
    "progress_signal": "Skip a tuple if max_i |H_i|≤|C|−3, since even the union bound loses. Retain the first explicit C and shifts with N>2^{|C|}; enlarging one branch alone is not evidence of a gain."
  },
  {
    "idea": "Test seven equally spaced omission windows without prescribing Fano witnesses. Take two-interval C=G∖B, a window D of at most two intervals with |C|−|D| equal to 1 or 2, and windows D+id for 0≤i≤6.",
    "why": "Each pair of windows can use its own translate of C. Validity can be decided before doing any family count, and the parameter search is smaller than for seven independent offsets.",
    "compute": "Compute T={t:D+t⊆C} by interval containment. The full windows, and hence all their subsets, are pairwise compatible exactly when kd∈T−T for every 0≤k≤6. On passing tuples compute N=Σ_{∅≠J⊆{0,…,6}}(−1)^{|J|+1}2^{|⋂_{i∈J}(D+id)|} by endpoint sweeps.",
    "progress_signal": "The seed C={0,1,3}, D={0}, d=1 in Z/7 gives N=8. A strict win requires both the displacement test and N>2^{|C|}."
  },
  {
    "idea": "Look for a profitable exchange from the canonical family using a thickened Singer difference set. In Z/(q²+q+1), take a Singer line L, I=[0,r], C=L+I, and B=G∖C.",
    "why": "Maximum matching optimizes all proposed exchanges at once. Exceptional one- or two-point hole sets lying in translates of I are mutually compatible because L−L=G. Start with r>0: at r=0, adding any outside singleton costs all 2^{q+1}−q−2 canonical holes of size at least two, at least as many as the q² available outside singletons for q≥2.",
    "compute": "Let E be the eligible exceptional holes not contained in C. Join X∈E to H⊆C if no translate of C covers H∪X. Search downwards from C, pruning at compatible H and stopping after |E| distinct conflicts per X. This preserves every positive Hall deficiency, since a truncated vertex already has at least |E| neighbors. Compute the maximum matching size ν.",
    "progress_signal": "If ν<|E|, recover a deficient set J by alternating paths. The retained canonical holes together with J give exactly 2^{|C|}+|E|−ν members; J and its full conflict neighborhood certify the gain."
  },
  {
    "idea": "Search complements of two Singer lines, first C={0,1,3,9}∪({0,1,3,9}+1) in Z/13, then C=L∪(L+a) at q=3,4.",
    "why": "This is an exhaustive witness-mask search, and q≥5 can already be excluded. If the smallest selected witness mask has size r≥2, fix such a mask. Each member supplies at least r−1 ordered witness pairs whose first witness is in that mask. Each first translate shares a line with only two others, overlapping those in at most q+2 points and all others in at most four. Thus |F|≤2(2·2^{q+2}+16(v−3)), v=q²+q+1. This is 1408<2048 at q=5 and stays below 2^{2q+1} thereafter. A singleton witness forces a canonical family.",
    "compute": "Enumerate distinct holes H in pairwise intersections of translates of C. Group them by W(H)={s:H⊆C+s}, weighting each mask by its number of holes. Find a maximum-weight clique with adjacency given by nonempty mask intersection.",
    "progress_signal": "For the displayed parameter B={5,6,7,8,11,12}, weight 129 suffices. For q=4 the target is strictly above 512. The selected masks reconstruct the family exactly."
  },
  {
    "idea": "Test a Singer line itself as B, starting with B={0,1,3,9} in Z/13 and escalating only to q=4,5.",
    "why": "The support P(S)={i:B+i⊆S} captures compatibility exactly. Singleton supports cannot beat a star. For minimum support size r≥2, counting ordered witness pairs through a fixed minimum support gives |F|/2^{q²}≤2q(q+1)/2^q<1 for q≥7.",
    "compute": "For q=3 enumerate the 8192 subsets directly. For larger q enumerate distinct unions U of at least two lines. In decreasing inclusion order compute w(U)=2^{v−|U|}−Σ_{V⊋U}w(V), the number of sets whose contained lines have union U. Find a maximum-weight clique joining U,V when U∩V contains a line.",
    "progress_signal": "Winning weights start at 513, 65537 and 33554433 for q=3,4,5 respectively. An exact upper bound at the star size also settles that parameter globally."
  },
  {
    "idea": "Test one-hole intervals B=[0,a−1]∪[a+1,a+b] with separate omission budgets r,s on consecutive arcs of lengths m,n−m.",
    "why": "Both the size screen and the pair test are inexpensive. Unlike a test for a long run of ones, the pair test allows the omitted position of B to be either absent or present.",
    "compute": "Write H(k,t)=Σ_{j=0}^t binom(k,j). First require N=H(m,r)H(n−m,s)>2^{n−a−b}. Build the prefix automaton avoiding both 1^a 0 1^b and 1^{a+b+1}, with zero bits costing one. For its min-plus transition matrix M compute P=M^m and Q=M^{n−m}. A bad cyclic intersection exists exactly when some states u,v satisfy P[u,v]≤2r and Q[v,u]≤2s: its zeros can be split between two members independently on each arc.",
    "progress_signal": "A size-screen survivor with no such state pair certifies a counterexample. A cheap size excess without the closed-walk test does not."
  },
  {
    "idea": "Test interchangeable even/odd omission budgets against a two-row target in Z/(2m). Use B={2i:0≤i<a}∪{2i+1:a−b≤i<a}, with 1≤b≤a−2, and budgets (r,s) or (s,r), 0≤r<s<m/2.",
    "why": "Odd shifts exchange the long and short rows. Only the same-budget and mixed-budget intersection cases need certification, even though different pairs may use different shifts.",
    "compute": "With H(t)=Σ_{j≤t, j≥0}binom(m,j), first require N=2H(r)H(s)−H(r)²>2^{2m−a−b}. Track present-run lengths (p,q) capped at a while appending each even/odd column (e,o). Reject if the new lengths satisfy p′=a,q′≥b or if q=a,p′≥b; the old q accounts for the carry of an odd shift. Weight by x^{1−e}y^{1−o} and take the trace of the mth transfer-matrix power.",
    "progress_signal": "Every coefficient in the hole-count rectangles [0,2r]×[0,2s] and [0,r+s]² must vanish. Together with the strict size screen this is exact, since every hole pattern in either rectangle splits between the corresponding two budgets."
  },
  {
    "idea": "Test the anchored neighbor-hit trade on the quotient before attempting any fibre lift. Use the three-run target 1^r * 1^{r+1} * 1^{r+2}, where the stars are unrestricted.",
    "why": "On the 2h shifts ±1,…,±h, require at least u hits with the anchor or 2h−u+1 without it, where 1≤u≤h. The thresholds force a shared shift for every pair not sharing the anchor. A height-d lift cannot produce the first violation: its density is at most the dth power of the quotient rule's density.",
    "compute": "Use a cyclic prefix automaton for the four completions, with transition matrices M_0,M_1 for a miss or hit and M=M_0+M_1. Put T(b,X)=tr(M_b X^h M^{m−2h−1} X^h). Sum coefficients of degrees below u in T(0,zM_0+M_1)−T(1,M_0+zM_1). The terms count admitted outsiders by misses and removed anchor members by hits.",
    "progress_signal": "A positive integer difference is the exact gain over 2^{m−|B|} on the quotient. A nonpositive difference rules out all full-fibre lifts of that parameter."
  },
  {
    "idea": "Repair a fixed star against a row-permutation orbit in Z_m×Z_5, with even m coprime to 5 and B={(r,0):r≠0}∪{(0,1),(0,2)}.",
    "why": "The exceptional row and witnessing column may vary by pair. Row symmetry reduces seed compatibility to one test per overlap size, but counting the repaired star is costlier than the preceding searches.",
    "compute": "Choose a seed with mask E in row 0, P on s nonzero rows and Q elsewhere. Test two seeds for each feasible overlap of their P-rows. If all pass, admit every seed superset and retain exactly the B-star members compatible with every seed. For exact counting, a row word contains a translate iff some column j appears in every row except one, which contains j+1 and j+2. Use this recognizer to detect a guessed incompatible seed; determinize before counting the accepted length-m words.",
    "progress_signal": "Passing overlap tests and an accepted-word count strictly above 2^{4m−1} certify the parameter. Counting accepting paths of the nondeterministic recognizer would not certify distinct members."
  },
  {
    "idea": "As a higher-cost search, use reflected Fano triples in two rows of Z_3×Z_7×Z_m, gcd(m,21)=1. Let B fill rows 0 and 1 except for D×{0} and (−D)×{0}, respectively, with D={0,1,3}.",
    "why": "The two rows cover the same pairs but different triples, and their witnesses must agree on both shift and slice. Exact profile compression is possible, although it optimizes only unions of whole profiles.",
    "compute": "Classify each row's holes as empty, one of 42 nonempty patterns in a single slice, or dead. Record slice 0 and equality among other slice labels. A profile with u distinct unmarked labels and b dead rows has weight (m−1)_u(2^{7m}−1−42m)^b, with falling factorial notation. Discard self-conflicting profiles and join two profiles in conflict if some representatives lack a common witness. For m≥7 it suffices to try disjoint unmarked labels across the pair: identifying labels can only add witnesses. For smaller m test all feasible identifications.",
    "progress_signal": "An independent collection of explicit profiles with summed weight above 2^{7m+6} certifies a counterexample. Failure to reach that weight excludes only this profile construction."
  }
]
