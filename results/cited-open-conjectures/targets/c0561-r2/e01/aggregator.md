[
  {
    "idea": "Optimize over all pair-symmetric antichains on n=2m. Treat matching stars and three-regime staircases as starting cases, not separate searches.",
    "why": "This covers every antichain invariant under pair permutations and endpoint swaps. The matching-star seed (m,d,a,b)=(15,7,2,4) clears the size bound by 19,110, but its middle rank shatters an 8-set; it is not a counterexample.",
    "compute": "Write p,e for the numbers of full and empty pairs. Up to complementation restrict to e≥m−d: a staircase's smallest p and e occur together, and if both are below m−d that profile shatters d+1 singly inspected pairs. A probe inspects a whole pairs and b=d+1−2a singletons, leaving c=m−a−b untouched. A trace takes both endpoints on i whole pairs, neither on j, one on the rest, and l singletons. Profile (p,e) realizes it iff p≥i, e≥j and max(0,p−i−l)+max(0,e−j−b+l)≤c. Forbid one trace per a, delete its realizing profiles, and maximize the sum of m!·2^(m−p−e)/(p!e!(m−p−e)!) along a strictly increasing (p,e) staircase.",
    "progress_signal": "Use the staircase optimum as an upper bound before fixing all holes. Prune at C(2m,d); otherwise branch only on a probe type shattered by the current optimum. A winning leaf supplies the profiles, exact size, and one missing trace per type. A fully fixed hole tuple costs O(d³) arithmetic operations; the number of tuples is not polynomially bounded."
  },
  {
    "idea": "Search rank assignments over a core with one symmetric tail. Try overlapping stars first, then six-cycle and Fano-plane perturbations.",
    "why": "The overlapping-star seed (n,d,a,b,overlap)=(16,4,3,2,0) has 1,828 members against 1,820, and each rank separately has VC-dimension at most 4. The defect is specific: two points of X and three outside X∪Y are shattered jointly. The cycle and Fano variants allow more independent rank changes while retaining the same cheap certificate.",
    "compute": "For stars use |X|=2a−2, |Y|=2b−1 and the proposed three rank cutoffs; vary overlap as well as a,b. For the six- or seven-point cores assign a tail rank r(B) or omit each core-mask orbit, requiring r(B)>r(D) for retained B⊊D. With tail size m, M=Σ_B C(m,r(B)). For P⊆I in the core let H(I,P)={r(B):B∩I=P}. Let G(I) be the largest, over P, consecutive run in [0,m] missing from H(I,P), including endpoint gaps and assigning m+1 to an empty H. Then D=max_{I:G(I)≤m}(|I|+m−G(I)). For stars, compress masks to counts in X-only, overlap, and Y-only, retaining their binomial multiplicities.",
    "progress_signal": "Keep assignments with D≤d and M>C(n,d). A gap covering [j,j+m−k] certifies a missing trace with j ones on k tested tail points. The cycle and Fano checks use at most 3⁶ and 3⁷ core trace pairs per assignment, respectively; the costly part is searching assignments."
  },
  {
    "idea": "Find the exact maximum-weight antichain in the two-tag Gray-code twists of a Hamming ball.",
    "why": "Every admitted profile already satisfies a common VC certificate, so there is no separate trace search. Taking minimal profiles of an upper set and optimizing over all profile antichains are the same optimization.",
    "compute": "Let i,j,k count selected X points, omitted Y points, and selected ordinary points, respectively. Admit tag word z when i+j+k+dist(z,G)≤d, using the proposed Gray centers indexed by i, or by i+floor(j/2) with no ordinary block. On a (d+1)-probe prescribe all tested bulk errors and tags opposite the center at those tested counts. Each additional bulk error repairs at most one tag disagreement. Weight profiles by C(|X|,i)C(|Y|,j)C(|Z|,k) and order by actual inclusion, hence decreasing j. Compute total weight minus maximum flow in the weighted Dilworth network, routing strict comparisons through unit upward steps on the full grid.",
    "progress_signal": "Start with the two-block version: its network has O((|X|+1)(|Y|+1)) vertices and arcs. An optimum above C(n,d) gives selected profiles recoverable from the cut; together with the prescribed missing traces this is a complete certificate."
  },
  {
    "idea": "Optimize the two-central-layer block word rather than enumerating all ternary words.",
    "why": "On n=2m+1, each block count h can use rank m, rank m+1, or neither. Sperner imposes only the adjacent prohibition LU, so an exact upper bound for a partially constrained search takes linear time in the block size b.",
    "compute": "For a probe taking s block points and t=d+1−s outside, a letter of rank r at h realizes trace counts (x,y) iff x≤h≤x+b−s and y≤r−h≤y+n−b−t. To prescribe a hole, delete exactly those letters. Maximize Σ_h C(b,h)C(n−b,r−h) over remaining letters with a three-state word DP; blanks contribute zero. If the maximizing word shatters a probe type s, branch on which (x,y) it must miss.",
    "progress_signal": "A DP value at most C(n,d) eliminates every word in that branch. A larger value with no shattered probe type yields the word and one missing count pair per s. Exhausting the branches settles the whole (m,b,d) slice, not just sampled words."
  },
  {
    "idea": "Add one marked coordinate to the matching model and vary its assignment without changing cardinality.",
    "why": "In the five-rank construction the switch threshold changes only traces on probes containing the marker. Size and all unmarked-probe tests can therefore be reused across the entire threshold sweep.",
    "compute": "With p full pairs, keep base ranks r4,r5 for p<a, r3 for a≤p≤b, and r1,r2 for p>b, where r1<r2<r3<r4<r5. Mark ranks r1,r4 and those r3 profiles with p≥t. A base profile of rank r has e=m−r+p empty pairs; use the matching-profile weight and realization test from the first search. First test probes of d+1 pair coordinates ignoring the mark. Only if they pass, sweep t and test probes of d pair coordinates plus the marker, enforcing its prescribed bit.",
    "progress_signal": "Discard all t together if size fails or an unmarked probe is shattered. A winning t needs the same positive size excess and one missing trace for every marked and unmarked probe type."
  },
  {
    "idea": "Batch the few-block rank rules: overlapping thresholds, heavy/light shadow swaps, incompatible shifts, nine-cell rank tables, and two-marker crossing penalties.",
    "why": "These constructions differ in how they select count vectors, but have the same exact containment and trace tests. Cheap single-orbit pruning removes several misleading size surpluses before testing combinations of ranks.",
    "compute": "For block capacities m_i enumerate retained vectors f, treating markers as singleton blocks and deleting dominated vectors only in constructions that take maximal members. Sum ∏ᵢ C(m_i,f_i). Immediately reject if any retained orbit has Σᵢ min(f_i,m_i−f_i)>d, its exact individual VC-dimension. For every probe vector s of total d+1 seek t≤s such that no retained f lies in [t,t+m−s]. For a rank-r box, intersect with that window and check whether the coordinate intervals are nonempty and their endpoint sums bracket r. For two-marker penalties, the equivalent empty-rectangle test uses nine marker grids.",
    "progress_signal": "Keep a positive size excess only with a missing window for every s. Skip the stated (6,6,6) heavy/light seed and (8,2,8) overlapping-threshold seed: each already has a single retained orbit shattering d+1 points."
  },
  {
    "idea": "Search opposite-order colex prefixes, first on two ranks and then on three ranks with cyclic block orders.",
    "why": "The two-rank version has an exact shadow deletion and a useful parameter prune. The three-rank extension tests whether an independently truncated middle layer can block the traces supplied jointly by the outer layers.",
    "compute": "For upper prefix P_h(a,b) and reverse lower prefix V of rank r, retain P_h(a,b)∪(V∖P_r(a,b)). With a surviving lower member, skip a≥h+d: a disjoint (d+1)-set in [a] gets its empty trace from that member and all nonempty traces from the upper layer. For other parameters test a trace by its smallest possible upper fill and largest possible lower fill. For cyclic three-rank prefixes use counts in the three blocks and two singleton pivots, apply the shadow deletions, sum binomial orbit weights, and test the windows [t,t+m−s].",
    "progress_signal": "Record cutoffs, surviving profiles, exact excess, and one missing trace per probe type. The 242-versus-210 three-rank seed is only a size benchmark: X∪Y is shattered."
  },
  {
    "idea": "Optimize antichains in the conditional-marker Hamming ball on triples, restricting the search to short ordinary tails.",
    "why": "The VC cap is automatic, as in the Gray-tag search, but the profile network is larger. The whole range s≥2d−1 of ordinary-tail sizes is excluded: tail Lubell bounds in each fixed triple word sum to at most C(n,d) by Vandermonde.",
    "compute": "For t triples of types (a,b), where a is the selected nonmarker count and b the marker bit, charge a+(b XOR [a=2]). Admit profiles of total cost at most d including tail rank r. Weight a histogram h by C(s,r)t!·2^(h[1,0]+h[1,1])/∏h[a,b]!, then use weighted Dilworth with all profiles available for transit. The network has O((s+1)C(t+5,5)) vertices and arcs. A missing trace selects all inspected nonmarkers and ordinary points and sets inspected markers opposite the flip evaluated with untested nonmarkers zero.",
    "progress_signal": "For s<2d−1, extract a profile antichain only if its exact optimum exceeds C(3t+s,d). Each attempted repair of a prescribed marker mismatch costs an additional nonmarker in that same triple, so the trace certificate applies unchanged to the extracted family."
  },
  {
    "idea": "Use one oriented-pair trace engine for tilted cuts, three-rank score switches, singleton-chain promotions, and reversed-compression cutoffs.",
    "why": "These rules distinguish left from right and therefore escape the first search. Several pass the size test, but their trace histograms are more expensive; screen by size first. In particular, the (m,a,b)=(10,3,13) score switch fails on a five-left, five-right transversal.",
    "compute": "Enumerate histograms h of 00,10,01,11 and any ordinary-tail rank. Apply the chosen score or promotion rule, deleting extendible profiles when maximality is required. Sum multinomial weights times tail binomials. Refine each (d+1)-probe shape into counts of the nine partial words in {0,1,*}². A refinement occurs in h exactly when an integral flow routes its nine supplies to the four compatible state demands h; a tail rank r is compatible with j ones on k tested tail points iff j≤r≤j+s−k for tail size s. For additive scores, coefficient extraction gives the same test directly.",
    "progress_signal": "A positive parameter needs one refinement infeasible for every retained profile for each probe shape. There are C(m+8,8) pair refinements before tail tests, so reject a parameter as soon as one shape has all refinements realized."
  }
]
