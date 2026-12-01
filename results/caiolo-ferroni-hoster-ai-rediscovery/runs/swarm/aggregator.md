[
  {
    "id": "F1",
    "idea": "Pointed Steiner-quadruple gluing. In each of two binary affine spaces mark p=0 and make selected zero-sum quadruples the circuit-hyperplanes of a rank-4 matroid. Take their parallel connection at p, optionally deleting p. Use unequal side sizes or vary how many of a fixed number of marked blocks contain p. Keep a surviving 4-circuit and more than 14 points.",
    "why": "The finished rank-7 matroid is not paving. Moving a block onto p can change the glued coatom count while preserving both component flag vectors and the glued constant coefficient. This isolates a possible root collision better than merely increasing the ground-set size. None of the proposals supplies a certified counterexample; the exact cases reported favor the conjecture.",
    "compute": "Count flags downward by pairs of component flats of equal p-membership, recording rank, size and membership. Pair rank is the sum of ranks minus the membership bit. For deletion, retain exactly the pairs whose rank does not drop on erasing p. With u marked blocks through p and v avoiding p on a side of size q, hyperplane counts by (size,bit)=(4,1),(4,0),(3,1),(3,0) are u,v,C(q-1,2)-3u,C(q-1,3)-u-4v. Lower steps are binomial choices. Common test throughout: from the flag counts f(T) compute β(D)=Σ_{T⊆D}(-1)^(|D|-|T|)f(T) and G(z)=Σ_S β([r-1] minus S)z^|S| over nonconsecutive S⊆[r-2]. The exact polynomial is H*(x)=(1+x)^(r-1)G(x/(1+x)^2).",
    "progress_signal": "At fixed side sizes and block total, G is affine in the number of blocks through p: isolate the negative intervals of its at-most-quartic discriminant and intersect with the feasible integers. A hit must give the block lists, H* and the exact negative discriminant. In higher-degree entries below, a Sturm count of fewer negative roots than the degree of the square-free part of G also certifies failure; positive discriminant alone does not certify success.",
    "from": ["9", "25"]
  },
  {
    "id": "F2",
    "idea": "Directly sum a generically enlarged projective geometry with a uniform factor. Prioritize PG(6,q) plus m generic points, summed with U(2,q+1); the lower-rank variant is PG(2,q) plus m generic points, summed with U(4,q+4). Use q≥3.",
    "why": "The rank-9 variant identifies a particular pair to test: at m=0 two of the four gamma roots escape the leading large-q scale. They are real on the next scale at m=0, but m near q or q² changes the competing coatom populations. A degree drop in the limiting polynomial is not itself a counterexample.",
    "compute": "For a geometry of vector dimension d, proper flats have type (u,j): a u-space and j generic points, u+j<d. An upward step to (v,k) has weight [d-u choose v-u]_q C(m-j,k-j); add the unique top. Multiply by ordinary uniform-factor flat transitions and apply the F1 flag transform. For the rank-9 case this takes at most 87 types and gives an exact quartic.",
    "progress_signal": "On m=cq and m=cq², isolate any slope interval losing a pair of real roots, then certify at a finite prime power and integral m by Sturm. Alternatively, certify that the escaping pair stays real across a whole crossover.",
    "from": ["13", "29"]
  },
  {
    "id": "F3",
    "idea": "Tip-deleted rank-6 spike with adjustable transversal closures. Over F_p[i], p≥7 prime and p≡3 mod 4, take columns (d_j,a), where d_1,…,d_5 are a basis and d_6 is minus their sum. The six slope sets are F_p,F_p,F_p,[0,k),[0,k), and [0,h)∪(i+[0,p-h)), with 2≤k≤p and 0≤h≤p.",
    "why": "Changing h preserves the flats through rank four but replaces six Boolean hyperplanes at a time by one circuit hyperplane. The number of replacements is known exactly, not estimated from incidence growth.",
    "compute": "At h=0 count flags among thin transversals on at most five legs and thick unions of one to four whole legs, of rank one plus their support size. Below a thin flat use Boolean counts; inside a thick flat choose supports and multiply leg lengths for singleton choices. If the baseline gamma vector is (a,b,c), the new one is (a-B,b-52B,c-136B), B=hp²k², since each closed six-transversal replaces six distinct five-transversals.",
    "progress_signal": "The quadratic discriminant in B has leading coefficient 2160. For each p,k test just the feasible h nearest its clipped vertex. Unequal leg lengths are the target; the supplied equal-length asymptotic has positive discriminant.",
    "from": ["27"]
  },
  {
    "id": "F4",
    "idea": "Rank-7 truncation of the bicircular matroid on doubled K(4,4), with three diagonal cell multiplicities changed to a,b,c≥4. Equivalently, match cell elements to row or column gates, then to seven sinks.",
    "why": "Two flags ending at the same rectangle hyperplane can have a(b+2)(c+2) versus 32 maximal refinements. Despite this disparity, only four exact evaluations determine the entire three-parameter gamma cubic.",
    "compute": "Below the cap a flat consists of a full rectangle I×J, possibly empty, and a singleton-edge forest on the remaining gates. Its rank is |I|+|J| plus the forest size. Descend by choosing a subrectangle and forest, weighting forest edges by their cell sizes; in the selected restriction these edges are coloops. Apply F1. Each diagonal cell can be singled out only once per flag, so G is symmetric multiaffine in a,b,c. Interpolate on a=b=c=4,5,6,7 in the elementary symmetric basis.",
    "progress_signal": "Isolate the discriminant on (a,b,c)=(t²,t,4). Also test the four coefficient cubics in the shifted elementary basis at common rational separators: alternating signs there would exclude the entire a,b,c≥4 orthant, not just the diagonal.",
    "from": ["40"]
  },
  {
    "id": "F5",
    "idea": "Full affine-fiber lifts of a binary circuit. For m≥5 and k≥2 take every (c,u), where c runs over the standard basis of F₂^(m-1) and its sum, and u runs over F₂^k. Prioritize k=m-2 and k=m-3.",
    "why": "At one middle rank a whole affine fiber branches heavily below, while a graph of a linear map branches heavily above. This reaches ranks and sizes far beyond the reported small binary search with only 1+(m-1)(k+1) types. The supplied (5,2) gamma quadratic has discriminant +423913969.",
    "compute": "A nonempty type (p,j) records projection and kernel dimensions. Inside it, the count of type (b,i) is [j choose i]_2·2^(b(j-i)) times C(p,b), replacing C(p,b) by C(m,b) when p=m-1 and b<p. Add a unique bottom. Set Q₀=Q₁=1, Q_d=Q_(d-1)-zQ_(d-2), A_bottom=1. Sum (-1)^(d+1)N(v,u)Q_d A_u over proper lower types u to obtain A_v, with d the rank gap. At the top replace Q_d by Q_(d-1) in this sum to obtain G.",
    "progress_signal": "Sturm-count both diagonals through, for example, (22,20) and (23,20). A root deficit at a named pair is decisive; a complete real-root count at rank 41 or 42 is stronger positive evidence than another small binary example.",
    "from": ["5", "21", "37"]
  },
  {
    "id": "F6",
    "idea": "Bicircular matroids of unevenly thickened 5- and 7-cycles. Include the 5-cycle (a,2,b,2,c), and the 7-cycles (m,m,1,n,1,n,1), (a,b,2,c,2,d,2), and alternating heavy/light classes of proposal 8. Require more than 14 points and a bundle of size at least four.",
    "why": "The gammoid and bicircular descriptions give the same matroids: an edge can be matched to either endpoint. Adjacent and separated heavy bundles affect alternating-rank flags differently. The five-cycle gives a quadratic test before the seven-cycle cubic.",
    "compute": "Use statuses absent, singleton, full on thick links and bits on unit links. Represent full by two edges for the rank test. Rank is the vertex count minus the number of tree components, including isolates; retain a profile iff adding any missing edge increases rank. Weight upward transitions by the sizes of bundles newly singled out. Apply F1. Each coefficient is multiaffine in individual link sizes.",
    "progress_signal": "Eight evaluations determine the five-cycle slice; solve its discriminant inequality in a at fixed b,c. Sixteen determine the four-variable seven-cycle slice; isolate the quartic or lower discriminant in d. Prefer bounded light bundles over proportional growth where Boolean tree hyperplanes dominate.",
    "from": ["4", "8", "11", "24"]
  },
  {
    "id": "F7",
    "idea": "Rank-7 bicircular matroids on three triangular blades arranged in a windmill or chain, with independently thickened edges. Allow a spoke per blade to be absent in the windmill, giving the subdivided claw. Use the proposed slices with at least one 4-point bundle and more than 14 points.",
    "why": "These endpoint-transversal proposals share one computation. A union of two rims can have both many lines below and many hyperplanes above, while a hub-supported flat of the same rank has few extensions. The claw and unit-spoke windmill expose this contrast most cheaply.",
    "compute": "Use F6's rank test on the actual support graph, dropping absent edges and using bits for unit edges. This avoids treating a lone spoke as a cyclic bundle. For the claw take inner multiplicities (2,2,s) and outer multiplicities (t,t,t): eight evaluations recover G. For the windmill with unit spokes, symmetry and multiaffinity reduce the three rim variables to four evaluations. Reuse the same transfer on the triangle chain with connector size fixed at two.",
    "progress_signal": "Isolate all failing intervals on the cheap claw and windmill slices before expanding the graph search. A negative cubic discriminant is decisive even if the weaker Newton test g₂²≥3g₁g₃ passes.",
    "from": ["7", "20", "23", "36", "39"]
  },
  {
    "id": "F8",
    "idea": "One-rank extensions of modular sparse-paving packings. On Z/p mark the first h zero-sum k-subsets as circuit-hyperplanes of N. Take the rank-(k+1) truncation of N directly summed with q coloops, for k≥5, prime p>max(k,14), q≥2 and 1≤h≤C(p,k)/p.",
    "why": "The marked k-circuits survive in rank k+1, so the finished matroid escapes the paving exclusion. The packing density can be swept exactly without constructing any of its blocks.",
    "compute": "Below the truncation top use product flats of total rank at most k. In N all flats below rank k-1 are ordinary subsets; the rank-(k-1) flats consist of h marked k-sets and C(p,k-1)-kh ordinary (k-1)-sets. Descend using binomials within each, and independently on the coloop side. A chain visits at most one marked-hyperplane layer, so G is affine in h. Apply F1.",
    "progress_signal": "At k=5 the quadratic gamma discriminant is at most quadratic in h: endpoints and integers adjacent to its vertex settle every feasible density at fixed p,q. Go to k≥6 if that whole slice has positive sign.",
    "from": ["41"]
  },
  {
    "id": "F9",
    "idea": "Point 2-sums of two truncated line pencils. On the left take tip p=e₀, one spoke of columns e₁+jp of length A and s spokes of length two on independent directions. Truncate to rank four; do the same with B,t on the right, then 2-sum at p. Take A,B≥4 and s,t≥2.",
    "why": "The same AB pairs of long-line points support both dispersed Boolean-hyperplane flags and flags concentrated through one rank-3 flat. The numbers of spokes tune their relative contributions, without increasing the number of flat types.",
    "compute": "Local avoiding flats are singletons on a support of at most three spokes; through-tip flats are unions with the tip of at most two whole spokes, plus the local top. Combine equal-bit pairs as in F1 and omit the tip-only pair after deletion. Upward, choose new short spokes binomially; multiply by two per new singleton short spoke and by the long length for a newly singled long spoke. The resulting cubic is separately affine in A,B.",
    "progress_signal": "Fix s=2 and start with t=3. Four evaluations determine G for every A,B at these spoke counts. On A=B=N isolate the discriminant in N, retaining lower-order terms if the N⁸ coefficient vanishes.",
    "from": ["46"]
  },
  {
    "id": "F10",
    "idea": "One-step elongations of projective geometries with concentrated multiplicity. In vector dimension d=5 or 6, give points on a marked w-space multiplicity m≥4 and all others multiplicity two, with (d,w)=(5,2) or (6,3). For the resulting B use r_M(X)=min(|X|,1+r_B(X)).",
    "why": "Increasing m creates many thin flats inside one thick flat without changing its number of thick superflats. The plane version targets the cubic's highest coefficient; the line version is a cheaper quadratic control.",
    "compute": "Every chain has a prefix of B-independent sets and a suffix of full inverse images of subspaces. Put P_i=(q^i-1)/(q-1). The number of independent a-sets is the sum over h≤min(a,w) of C(a,h)(m-2)^h 2^(a-h) times ∏_{i<h}(P_w-P_i)∏_{h≤i<a}(P_d-P_i)/a!, with products starting at i=0. Below the largest independent set count subchains binomially; above its span count containing subspaces by Gaussian binomials. Apply F1.",
    "progress_signal": "At q=2,3 isolate all negative discriminant intervals in m, not just a bounded sample. The discriminant degrees are at most four and twelve, respectively for the line and plane constructions. Large q at fixed m favors real roots.",
    "from": ["26", "42"]
  },
  {
    "id": "F11",
    "idea": "Cographic K₃,₃ with an edge uv replaced by a chain of n doubled links, n≥4. This gives a simple nongraphic matroid of rank n+4 on 2n+8 points.",
    "why": "Complements of digons and of transversal cycles give exponentially different coatom incidences over flats of the same rank. Only one length parameter is needed, and the untouched core has eight edges.",
    "compute": "Encode a flat by its bridgeless complement: a core mask K and i doubled links. In state A all links survive; in B some are empty and none may be single. Require every retained edge to lie on a cycle. Residual nullity is i+nullity(K+uv) in A and i+nullity(K) in B. For nested core masks, A_i→A_j has weight C(i,j)2^(i-j); A_i→B_j and B_i→B_j have weight C(i,j). For residual nullity R compute G=(-1)^(R+1)Q_(R-1)+Σ N(-1)^(d+1)Q_d G_child over children of positive smaller nullity, d the drop and Q as in F5.",
    "progress_signal": "Check G(0)=20·2^n-6 independently, then Sturm-count the full residual's G as n increases. This tests beyond the small graphic examples without mistaking parallel graph edges for parallel matroid points.",
    "from": ["3", "19", "35"]
  },
  {
    "id": "F12",
    "idea": "Rank-7 truncations of projective pages sharing a spine S, optionally with free coordinate points. Use either dim S=5 with two one-direction pages and n free points, or dim S=2 with a seven-direction page and m one-direction pages. A page with direction space V contains all points of S⊕V.",
    "why": "Changing the number of free points or small pages changes which coatom types compete. Comparable flag populations are identifiable in advance; several first crossovers already favor the conjecture.",
    "compute": "A proper flat records its spine dimension s, its projected dimension a_i in each page direction space of dimension d_i, and j chosen free points. Rank is s+Σa_i+j. For an upward step multiply the Gaussian choices of enlarged spine and projections, the binomial choice of new free points, and q^((dim S-s_new)ΣΔa_i) for lifts. Aggregate identical one-direction pages by a binomial choice. Apply F1; G is cubic and its discriminant has degree at most 24 in the number of free points or small pages.",
    "progress_signal": "Test the next crossovers rather than repeating positive leading limits: n=cq³ for two pages, and m=1+c(q²+q+1) for attached planes. A negative leading sign must be realized at a finite admissible q to count.",
    "from": ["31", "47"]
  },
  {
    "id": "F13",
    "idea": "Graphic mixed theta matroids: join two terminals by a internally disjoint paths of length two and b of length three. Use a≥2, b≥1 and 2a+3b>14.",
    "why": "Exponentially many terminal-separating Boolean coatoms compete with a few terminal-merged coatoms of large Möbius weight. Replacing two short paths by one long path keeps the rank fixed, giving a controlled comparison outside the small graphic search.",
    "compute": "Use quotient states T_e(a,b) with an optional direct edge e∈{0,1}, and D(a,b) with a coloops and b triangle factors. Put S=(2+u)^a(3+3u+v)^b, U=u^a(3u+v)^b, J=(1+u)^a(1+3u+v)^b. From T_e the coefficients of u^i v^j in (1-e)U, S-(1-e)U and J-(1-e)U count quotients T₀(i,j), T₁(i,j) and D(i,j), respectively. From D use J for D children. Use F11's recurrence with quotient rank in place of nullity.",
    "progress_signal": "Compare a=b, a near 4√b, and splits at fixed a+2b. Use exact square-free Sturm counts: the gamma degree grows with rank, so discriminant sign alone can miss two nonreal pairs.",
    "from": ["2", "18", "34"]
  },
  {
    "id": "F14",
    "idea": "Two series classes on R₁₀. Over F₂ take the ten columns 1+e_i+e_j for edges of K₅, give 12 and 34 multiplicities a,b, then dualize. Sweep a+b≥8 with b from one to half the total.",
    "why": "At fixed rank and size, balancing the series classes changes the fraction of Boolean hyperplanes from vanishing to positive. The resulting regular examples retain an R₁₀ minor and are neither graphic nor cographic.",
    "compute": "A flat complement is a cyclic type (S,i,j): an eight-edge ordinary mask and two copy counts. Test cyclicity by binary rank after deletion of each multiplicity-one column. Nullity is |S|+i+j-rank. For nested masks the child weight is C(i,k)C(j,l); apply F11's recurrence. Check G(0)=17ab+14(a+b)+6.",
    "progress_signal": "Sturm-count balanced and extreme splits first, then intermediate splits at the same total. Cache the cyclic types across the sweep; the changing rank need not force enumeration of labeled subsets.",
    "from": ["6", "22", "38"]
  },
  {
    "id": "F15",
    "idea": "One-step elongations of partition matroids, optionally truncated. With block counts u_i and capacities k_i use r=min(R,|u|,1+Σmin(u_i,k_i)), where |u|=Σu_i. Use capacities (1,1,3) at rank six, (1,2,3) at rank seven, or all ones at rank six with lengths (s,k,k,k,k,1,…,1). Keep a line of length ≥4 and more than 14 points.",
    "why": "The dual-truncation and deleted-common-point constructions have the same rank oracle. A flag can make only one transition from individually chosen points to a closure forcing whole blocks. Imbalanced lengths are more informative than the all-large Boolean-hyperplane limit.",
    "compute": "For each block use counts 0 through min(k_i,n_i) and the full size n_i, without duplication. Keep a proper type iff adding one missing point of each available block raises rank. A transition u→v has weight ∏C(n_i-u_i,v_i-u_i). Aggregate repeated leg types in the all-ones case. Apply F1. For the first two capacity vectors the coefficient interpolation grids have just 16 and 24 entries.",
    "progress_signal": "Fix the third length in the rank-6 case, or the middle length in rank seven, and isolate the discriminant in a line length. For the truncated pencil only s=2,3 are needed to determine G for all s≥2.",
    "from": ["10", "16", "43"]
  },
  {
    "id": "F16",
    "idea": "The reflection matroid on e_i-ζ^a e_j, 1≤i<j≤6, 0≤a<m, with ζ a primitive m-th root, directly summed with U(2,n), m,n≥4.",
    "why": "Phase identifications and the independent line length tune different parts of a rank-8 gamma cubic. Unlike a computation with the displayed complex vectors, the support calculation needs only integers.",
    "compute": "A support consists of a zero block of size zero or at least two and a partition of the remaining six indices into phase blocks. Rank is six minus the number of nonzero blocks. In a coarsening, merging h old blocks into one surviving block has weight m^(h-1); absorbing blocks into the zero block has weight one. Add a line coordinate whose 0→1 step has weight n. Apply F1. The discriminant has bidegree at most (20,4) in (m,n).",
    "progress_signal": "At fixed m isolate the quartic in n. For a global test, split the m-axis at leading-coefficient zeros and discriminant-root collisions before searching the resulting sign regions for integer pairs.",
    "from": ["45"]
  },
  {
    "id": "F17",
    "idea": "Point 2-sums of homogeneous geometries: PG(2,q) with PG(3,s), or PG(5,q) with an arbitrary line U(2,m+1), m≥4. Delete the gluing point.",
    "why": "The first construction has middle flats rich in lower extensions but poor in upper extensions. The second gives an affine pencil in m. Both have positive supplied large-field leading signs, making small-field strips the sensible target.",
    "compute": "Use the equal-membership parallel-connection pairs and deletion filter of F1. Locally record dimension and whether the subspace contains p. A d-space has [d choose j]_q subspaces of dimension j; if it contains p, exactly [d-1 choose j-1]_q contain p. For the ordinary line use one marked and m unmarked points. These transitions give G without a deletion identity.",
    "progress_signal": "For the two-field case isolate the quadratic gamma discriminant on strips q=2,3 or s=2,3 first. For the line case isolate the cubic's discriminant as a polynomial of degree at most four in m. A uniform positive tail plus exact finite strips would exclude a whole subfamily.",
    "from": ["14", "30"]
  },
  {
    "id": "F18",
    "idea": "Nested cardinality caps in rank six: partition into A,B,C of sizes a,b,c and impose |I∩A|≤2, |I∩(A∪B)|≤4, |I|≤6. Use a≥4, b,c≥3 and a+b+c≥20.",
    "why": "This is not a uniform matroid. The distinguished line and rank-4 flat put two large refinement counts on the same flag, while the quadratic gamma test is exceptionally cheap.",
    "compute": "Proper flat types are (i,j,k) with i≤1 and i+j≤3, (a,j,k) with j≤1, and (a,b,k), retaining ranks at most five. Their ranks are i+j+k, 2+j+k and 4+k. Weight nested tuples by products of binomials as in F15. Individual choices before saturation give degree bounds (1,3,5), so a 2×4×6 grid recovers G.",
    "progress_signal": "Start with c=3 and solve g₁²-4g₀g₂<0 as a quadratic inequality in a at each b. Growing only c has a positive leading discriminant and is a poor first search.",
    "from": ["0"]
  },
  {
    "id": "F19",
    "idea": "In PG(2,q)⊕PG(3,s), freely adjoin a point on the union of a marked line from each side, then contract it. Equivalently subtract one from the old rank exactly when the old closure contains both lines.",
    "why": "The resulting rank-3 flat has (q+1)(s+1)+2 lines but lies in only s+2 hyperplanes. This tests a different imbalance from deleting a shared point in a 2-sum.",
    "compute": "In each block record intersection dimension i with the marked 2-space and quotient dimension j. Keep state pairs with i₁+i₂≠3; rank is Σ(i+j)-1[i₁+i₂=4]. In ambient dimension d over order v the upward weight to (I,J) is [2-i choose I-i]_v [d-2-j choose J-j]_v v^((2-I)(J-j)). Multiply block weights and apply F1.",
    "progress_signal": "Interpolate the gamma vector of bidegree at most (3,6) and isolate its quadratic discriminant on one-small-field strips. The positive corner coefficient 24 argues against sending both orders to infinity together.",
    "from": ["12"]
  },
  {
    "id": "F20",
    "idea": "Projective nested caps. In F_q^(a+b+2) fix A⊂B of dimensions a,a+b, with a,b≥3. For the rational span W of a point set put i=dim(W∩A), j=dim(W∩B)-i, k=dim W-i-j. Use rank k+min(4,j+min(2,i)), realized by generic contractions on the flag.",
    "why": "Unlike cardinality caps, mixed projective subspaces occur with large multiplicities. The two exceptional intervals can be tuned separately, but the equal-growth q=2 diagonal already has a positive limiting discriminant.",
    "compute": "Proper flat types have i∈{0,1,a} and j+min(2,i)<4, or (i,j)=(a,b), with k≤2 and rank below six. For an upward step to (I,J,K) multiply the Gaussian choices from remaining dimensions a-i,b-j,2-k by q^((a-I)(J-j)+(a+b-I-J)(K-k)). Apply F1; at fixed q the result is polynomial in q^a,q^b.",
    "progress_signal": "On unbalanced rays b=ha+c isolate the discriminant in q^a and intersect negative intervals with admissible powers. This decides the infinite tail without constructing its points.",
    "from": ["28"]
  },
  {
    "id": "F21",
    "idea": "Complementary projective caps. Map every projective point (a,b) of F_q^k⊕F_q^l by independent generic matrices (Pa,Qb) with two and four output rows, respectively. Use k≥3,l≥5.",
    "why": "This time the exceptional rank-2 and rank-4 flats are complementary rather than nested. Mixed flats make the computation costlier, and the supplied equal-dimension binary-parent limit favors the conjecture.",
    "compute": "Type (i,j,h) records the two pure intersection dimensions and the remaining mixed dimension. Rank is min(6,min(i,2)+min(j,4)+h). Keep proper realizable types with i<2 or i=k, and j<4 or j=l. Count subspaces downward: choose their pure intersections by Gaussian binomials, then use subspace Möbius inversion on each pure block to exclude larger intersections, with weight (-1)^e q^C(e,2) for an extra e-space. Apply F1.",
    "progress_signal": "Start at (k,l)=(3,5) and compute the exact discriminant polynomial in q. On dimension rays at fixed q, use the leading sign and isolate finite exceptions rather than inferring failure from a large contraction ratio.",
    "from": ["44"]
  },
  {
    "id": "F22",
    "idea": "Over F_Q, Q=q^m with m≥2, take all points of a fixed rational 5-space H and all points spanned by F_q-vectors in dimension eleven. Truncate to rank six.",
    "why": "A dense PG(4,Q) coatom and sparse PG(4,q) coatoms refine rank gaps at different rates. Mixed coatoms can dominate both, so a calculation retaining only the two extremes would not be an exact test.",
    "compute": "Descend from type (5,5,6), recording intersection dimension i with H, rational dimension a of that intersection, and projection dimension s. To reach (j,b,t), multiply [s choose t]_q q^((a-b)t)[a choose b]_q by Σ_e(-1)^e q^C(e,2)[a-b choose e]_q[i-b-e choose j-b-e]_Q, with impossible choices zero. Visit only proper ranks j+t≤5 and apply F1.",
    "progress_signal": "At q=2,3 isolate negative intervals of the exact quadratic gamma discriminant in Q and intersect them with Q=q^m. A negative interval containing no such power is not a witness. The supplied m=4 leading sign is positive.",
    "from": ["15"]
  },
  {
    "id": "F23",
    "idea": "Rank-(k+2) truncations of k disjoint uniform lines of lengths n_i≥4, k≥4: r(X)=min(k+2,Σ_i min(2,|X∩E_i|)).",
    "why": "All hyperplanes contain a whole line, but flats just below them can have bounded or unbounded numbers of hyperplane extensions. Symmetry gives a cheap test of unequal lengths, although the all-large k=4 limit is positive.",
    "compute": "Use proper profiles in {0,1,2}^k of coordinate sum at most k+1. A chain has weight equal to the product of lengths of lines ever singled out. Thus G is symmetric multiaffine: k+1 diagonal evaluations determine its coefficients on all elementary symmetric functions, not just its diagonal restriction. Apply F1.",
    "progress_signal": "At k=4,5 fix some lengths at four and isolate the discriminant in one growing length. Test shifted elementary-basis coefficients for common root separators before raising k.",
    "from": ["32"]
  },
  {
    "id": "F24",
    "idea": "Higher-rank partition matroids U(2,p)⊕U(3,n)⊕U(2,3)^k, starting at k=2. The duplicate rank-7 proposals with two arbitrary lines and a plane serve as a removable control, not a reason to repeat that search.",
    "why": "Uniform real-rootedness does not imply it for the direct sum. Nevertheless the rank-7 control has common separators even for unequal line lengths ≥3 and plane size ≥3: its gamma cubic is positive at -1 and negative at -1/10, bracketing three negative roots with -∞ and 0. Higher rank is the remaining target.",
    "compute": "Use permutations of contiguous standardized label blocks of ranks d_b. Retain words with isolated ascents and a final descent; if l_b is the relative last letter of block b, add z^(number of ascents)∏C(n_b-l_b,d_b-l_b). For a reproducible rank-7 separator check, expand around all sizes three: for 0≤i≤(1,1,2) componentwise, replace each binomial by C(3-l_b,d_b-l_b-i_b). The resulting 12 coefficient cubics have the stated signs, and their weights ∏C(n_b-3,i_b) are nonnegative. At larger k count shuffles by dynamic programming instead of listing permutations.",
    "progress_signal": "At k=2 start with p=C(n,2), which balances the two variable hyperplane populations. Six evaluations recover G for all p,n at fixed k by its bidegree (1,2). Use square-free Sturm counts for the quartic, including where its discriminant is positive.",
    "from": ["1", "17", "33"]
  }
]
