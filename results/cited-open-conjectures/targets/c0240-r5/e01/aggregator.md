[
  {
    "idea": "Compute the unrestricted optimum for targets with few holes. Start with D={0,…,r−1}∪{a}, B=G∖D, at r=5; then test the seven-hole pattern D={0,1,2,a,a+1,b,b+1}, starting at (n,a,b)=(17,4,10).",
    "why": "This searches every family for a given B, not just a construction. An optimal family of omissions can be closed downwards and translated to contain {0}. Skip intact arithmetic progressions: repeating the binary interval blocking code on each cycle of the step gives the canonical upper bound even for nonunit steps.",
    "compute": "Enumerate all subsets of D−d for d∈D, deduplicate, and join X,Y when X∪Y⊆D+t for some t. At r=5 there are at most 384 vertices. For a cheaper seven-hole first pass, require compatibility with each seed {−i,1−i}, i∈{0,a,b}; this leaves at most 512 vertices. Fibre pullbacks need not be searched first: projecting onto each of k disjoint fibre transversals gives valid base families, so the pullback optimum is at most the kth power of the base optimum.",
    "progress_signal": "A clique of 65 omissions at r=5, or 129 for seven holes, is an explicit counterexample. A matching upper bound on the unseeded graph settles that B; failure on the seeded graph alone does not."
  },
  {
    "idea": "Merge the seven-generator Fano perturbations into one search. Let V=Z/7, L_j=j−{0,1,3}, D=G∖B, and K(A)=⋂_{i∈A}(D+t_i). Admit every omission set contained in some K(L_j).",
    "why": "Two Fano lines share an index, which supplies the required translate. At n=7m, D={0,m,3m}, t_i=im, the seven K(L_j) are distinct singletons: the count is exactly 8=2^|D|. This is a tie, not a counterexample.",
    "compute": "Search two- or three-interval targets and seven-block prefix perturbations. Inverse designs with prescribed hole sets H_j feed the same search by taking D=⋃_{j,i∈L_j}(H_j−t_i); replacing H_j by K(L_j) can only enlarge the family. Put w(A)=2^|K(A)|. The exact count is N=Σ_j w(L_j)−Σ_{|A|=5}w(A)+3Σ_{|A|=6}w(A)−6w(V): only 36 intersection lengths per tuple.",
    "progress_signal": "Discard a tuple if every |K(L_j)|≤|D|−3. Otherwise retain n,D and the seven shifts exactly when N>2^|D|."
  },
  {
    "idea": "Optimize additions to one pivot star by weighted min-cut. Run the six-witness version first, then a pivot plus seven Fano witnesses, then the 14 shifts {0,1}×Z/7 in Z/m×Z/7 with gcd(m,7)=1.",
    "why": "This merges the five-satellite, eighth-star and neighboring-star proposals. It measures the gain from added sets against the pivot sets that must actually be deleted, counting a shared deletion only once.",
    "compute": "For designated shifts W, compute H(J)=2^(n−|⋃_{j∈J}(B+j)|) and invert over supersets to get exact signature weights w(T). Left vertices are nonpivot signatures containing at least three of five satellites, or containing a Fano line of seven satellites. Right vertices contain the pivot. Join disjoint signatures across the two sides. With source-to-left and right-to-sink capacities w and disjointness capacity greater than 2^n, a minimum cut maximizes gain(X)=w(X)−w(N(X)).",
    "progress_signal": "Positive gain gives the certificate directly: take the signatures in X and all pivot signatures outside N(X). The three searches use at most 64, 256 and 16,384 signatures respectively."
  },
  {
    "idea": "Test a Fano line of full columns plus two points in one layer: B=({0,1,3}×Z/m)∪({2,4}×{0}) in Z/7×Z/m. Start at m=2, where the profile search is unrestricted.",
    "why": "One graph of at most 784 vertices covers the search. Only m=2,3,4,5,6 are needed for counterexample discovery in this proposal; proper fibre pullbacks cannot produce the first violation.",
    "compute": "Let U record occupied columns in layer 0 and V record columns full in every other layer. Two profiles pass if a common shift of {0,1,3} lies in all four masks and the correspondingly shifted {2,4} lies in both U masks or both V masks. Keep self-compatible profiles and maximize clique weight with vertex weight (2^(m−1)−1)^(7−|V|). If |V|=3 occurs, that profile forces one fixed translate throughout the clique. Otherwise three columns are full and a fourth is full outside layer 0, giving density at most 28·2^(−4m+1), below target for m≥8. The cyclic product excludes m=7.",
    "progress_signal": "A clique of weight greater than 2^(4m−2) wins; at m=2 the target to beat is just 64 sets."
  },
  {
    "idea": "Search Singer difference sets, beginning with B={0,1,3,9} modulo 13. Merge the three-pencil and full-projective-plane searches by varying the set I of allowed lines.",
    "why": "At q=3 the full search is unrestricted and there are only 8192 point subsets. Three pencils give a cheaper restricted test at q=4. Distinct lines cover exactly 2q+1 points, which also supplies a large-q exclusion.",
    "compute": "The translates are the lines of PG(2,q), with n=q²+q+1. Group point subsets by their exact signature T of contained I-lines; obtain integer weights by enumeration or superset inversion on distinct line unions. Find a maximum-weight clique of nonempty signatures joined when they share a label. For a noncanonical family, counting ordered line pairs against a member of minimum signature size bounds its ratio to the canonical size by 2(|I|−1)/2^q. Thus three pencils, |I|=3q, need only q=3,4; the full plane needs only q=3,4,5.",
    "progress_signal": "Pairwise-intersecting signatures of total weight greater than 2^(q²) certify a counterexample: 513 sets suffice at q=3. Escalate to the full q=4,5 graphs only after the smaller searches."
  },
  {
    "idea": "Unify the thickened Fano patterns with one exceptional hole. In Z/(7m), m≥3, let the allowed hole region A consist of the full residue fibres indexed by D plus one point in fibre e. Test (D,e)=({0,1,3},2), ({2,4,5},6), and ({0,1,2,4},3).",
    "why": "The same compatibility graph for each pattern works for every m. Compression toward one marked point in each fibre preserves compatibility, so the profile search can capture an optimum, not just a lower bound.",
    "compute": "Encode omissions in each fibre as empty, marked singleton, unmarked singleton, or multiple, with weights 1,1,m−1,2^m−m−1. Two profiles pass if for some s both are empty off (D+s)∪{e+s}, and at e+s their combined omissions are guaranteed to fit in one point: both empty, one empty and one singleton, or both marked. Keep self-compatible profiles and weight each by the product of its letter weights. There are at most 14·4^|D| surviving profiles.",
    "progress_signal": "A clique and parameter m with integer weight sum greater than 2^(m|D|+1) certify B=G∖A. Reuse each graph or its clique-weight polynomials instead of rebuilding it for different m."
  },
  {
    "idea": "Test two full columns plus different extras in consecutive layers. In Z/5×Z/h take B=({0,2}×Z/h)∪({1,3}×{0})∪({1,4}×{1}).",
    "why": "Only h=4,6,7,8,9 need testing. This uses witnesses in different consecutive layers, rather than the single exceptional layer of the seven-column search.",
    "compute": "Record masks I,J in layers 0,1 and U of columns full in all remaining layers. For two profiles intersect the three masks componentwise to obtain A,C,L. Test whether some shift puts {0,2} in A∩C∩L and the correspondingly shifted extras ({1,3},{1,4}) in one of (A,C),(C,L),(L,L),(L,A). Use self-compatible profiles and vertex weights (2^(h−2)−1)^(5−|U|). A profile with |U|=2 forces one fixed translate; otherwise the density is at most 15·2^(−3h+2), below target for h≥10.",
    "progress_signal": "A clique of weight greater than 2^(3h−4) certifies a counterexample. The pair test is exact for whole profile classes because their least sets realize the tested masks."
  },
  {
    "idea": "Allow omission windows to move in seven clusters. Cluster i permits length L_i≤ceil(n/2) and starts in a cyclic interval P_i; D=G∖B has two or three interval components.",
    "why": "This perturbs the eight-member Fano tie without prescribing which translate witnesses each cluster pair. Both validity and size are computable from interval endpoints.",
    "compute": "Write I(a,L) for a length-L cyclic interval and E_i={a:I(a,L_i)⊆D}. Require P_j−P_i⊆E_j−E_i for every i,j, including i=j. Let h(x) be the largest remaining window length starting at x within any allowed window containing x, or zero if none. The exact family size is N=1+Σ_{h(x)>0}2^(h(x)−1): every nonempty omission set has a unique first point because 2(max L_i−1)<n.",
    "progress_signal": "The start-difference inclusions and N>2^|D| together certify a win. The baseline n=7m, P_i={im}, L_i=1, D={0,m,3m} gives equality only."
  },
  {
    "idea": "Merge the movable-hole orbit proposals: admit omissions covered by a length-h cyclic interval plus one arbitrary point. Search D=G∖B directly or generate it by thickening a cyclic difference cover.",
    "why": "The family size depends only on n,h, so it can be reused across candidate targets. Skip h=0: validity forces D−D=G, hence the family size n+1≤|D|(|D|−1)+2≤2^|D| for nonempty D.",
    "compute": "Put I={0,…,h−1} and T_d={t:I∪(I+d)⊆D+t}. Require ⋃_{t∈T_d: x∈D+t}(D+t)=G for every d,x. For h≥1 first reject n·binom(|D|,4)<binom(n,4), since every four-point set must be covered. To count, put L=n−h and use states 0≤i<j<L for the ages of the last two omissions. An omission sends (i,j) to (0,i+1), a nonomission to (i+1,j+1); discard transitions reaching age L. For transition matrix M the family size is N=2^n−tr(M^n).",
    "progress_signal": "Retain only a parameter with the full coverage table and N>2^|D|. Covering the two interval cores alone does not certify the movable holes."
  },
  {
    "idea": "Search threshold families for two unequal, jointly shifted runs. In Z/(2m) let B=I_a(0)∪I_b(m), where I_k(i) is the length-k interval ending at i and 2≤a<b<m.",
    "why": "This tests a mechanism distinct from the clique searches. It ranks last because its pair transfer matrix has (b+1)^4 states and its supplied equality seed is only the canonical star.",
    "compute": "For 0≤i<w≤m, score each contained I_a(i) and I_b(i+m). Compute the single-set score polynomial P and the bivariate score polynomial H for pairs whose intersection contains no translate of B. Scan antipodal columns with trailing run lengths capped at b. In the pair scan reject when the componentwise minima reach (a,b) or (b,a), including outside the scored windows. Close each path with its final counters swapped relative to its initial counters.",
    "progress_signal": "Set q=1+max{min(j,k):[x^j y^k]H>0}. This is the least valid threshold. The explicit parameters and exact polynomial tail Σ_{j≥q}[x^j]P>2^(2m−a−b) are required for a counterexample; no strict excess is supplied."
  }
]
