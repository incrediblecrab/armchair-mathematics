[
  {
    "idea": "Start with AG(3,q): perturb the three-line path and the three-plane configuration, both of which attain equality.",
    "why": "The path gives an unbounded sequence of integral big and nef classes with signed Euler characteristic exactly zero. Change individual weights rather than scaling the divisor. None of the supplied seeds is a counterexample.",
    "compute": "Use this common exact test for all rank-four entries below. Set z(∅)=z(point)=0, z(L)=c_L, z(H)=b_H, z(E)=a and D=aα−Σ_L c_L x_L−Σ_H b_H x_H. Write C(x,j) for the binomial polynomial, k_L for the number of planes through L, and B_L for their weight sum. The LLPP cubic is Q(t)=C(ta−1,3)−Σ_H C(tb_H,3)−Σ_L[(t(a−B_L)−1)C(tc_L,2)+2(k_L−1)C(tc_L+1,3)]. Then Q(1)=−χ_M([L_D⁻¹]) and V=6[t³]Q(t). For every flat interval A⊊B, including [∅,E], save rational masses on B minus A totaling z(B)−z(A), with mass on G minus A at least z(G)−z(A) for A⊊G⊊B. Concatenating these witnesses along a flag gives Definition 1.1 by (1.1).",
    "progress_signal": "For the path (0,0,0),(1,0,0),(1,1,0),(0,1,0), give its three lines weight s, their common plane 2s, every other plane containing a marked line s, and take a=2s+1; all other weights vanish. This gives (V,Q(1))=(3s²+6s+1,0). The second seed gives weight 1 to x=0, x=1, y=0 and takes a=2, giving (5,0). A successful perturbation needs Q(1)<0, V>0 and all interval witnesses."
  },
  {
    "idea": "Search Vámos extensions on paired legs, starting with asymmetric perturbations of two equality seeds.",
    "why": "These matroids are nonrealizable, so use the combinatorial cubic rather than a blowup argument. The sparse graph version costs only linear time per numerical test and reaches equality before any large search.",
    "compute": "For a graph on legs P_i, forbid the four-sets H_ij=P_i∪P_j on its edges. Start with heights z(F)=Σ_{P_i⊆F}c_i+Σ_{H_ij⊆F}d_ij on proper flats. In this subfamily Q(1)=C(a−1,3)−Σ_i[C(c_i,3)+(a−c_i−1)C(c_i,2)]−Σ_edges[C(d_ij,3)+(c_i+c_j)C(d_ij,2)+c_i c_j d_ij]. Scale all heights for V. For the complete graph minus one edge, also test the proposed independent pair and plane heights, grouping incidences by the two marked legs; the coarser symmetric proposals are special cases.",
    "progress_signal": "On four legs omit edge 34, take a=2, all c_i=0, and d_13=d_12=d_24=1 only: (V,Q(1))=(5,0). On five legs use edges 12,13,14,23,24,45, all d_ij=1, all c_i=0 and a=3: (21,0). Both seeds pass the flag test; prioritize changes that break their equal plane weights."
  },
  {
    "idea": "Merge the PG(3,q) line-spread searches; screen two plane weights by the number of heavy planes before choosing their positions.",
    "why": "At a=(q²+1)u, positive weight v on ordinary lines rules out a nef permutohedral lift: equality across the spread partition would force additivity across its blocks. Yet the numerical screen is affine in the number of heavy planes.",
    "compute": "Use the spread from the one-dimensional F_(q²)-subspaces of F_(q²)². Give spread lines weight u, other lines v, and j planes weight B instead of b. Every plane contains one spread line and q(q+1) ordinary lines, so both V and Q(1) from the common cubic are affine in j, independent of placement. Intersect the two strict linear inequalities with 0≤j≤(q+1)(q²+1). Only for surviving integers test placements: a single plane, an explicit ordered subset, or planes dual to the elliptic quadric xy=z^(q+1).",
    "progress_signal": "An empty integer interval eliminates every placement at those weights. A surviving j is not a certificate: placement still affects nefness. If the two-line-weight search stalls, distinguish one spread line and split ordinary lines according to whether they meet it; this adds incidence types genuinely absent from the affine-in-j screen."
  },
  {
    "idea": "Scan the symplectic two-line-weight cone of PG(3,2^m).",
    "why": "This has the cheapest complete nef test among the asymmetric projective searches: three scalar bounds replace all flag LPs.",
    "compute": "Fix a nondegenerate alternating form. Give isotropic lines weight u, ordinary lines v, and every plane b. Require u,v≥0, b≥max((q+1)u,u+qv), and a≥(q+1)b−q min(u,v). In the common cubic use (q+1)(q²+1) planes, the same number of isotropic lines, q²(q²+1) ordinary lines, k_L=q+1 and B_L=(q+1)b. For fixed q,b,u,v, isolate the integer intervals in a satisfying both cubic sign tests.",
    "progress_signal": "The nonliftable seed (q,a,b,u,v)=(2,6,2,0,1) gives (V,Q(1))=(16,10). Start at the least nef a on both sides of u=v; unlike a test over sampled dilates, root isolation can exclude an entire a-slice."
  },
  {
    "idea": "Search the seven-element dual Fano matroid before larger asymmetric geometries.",
    "why": "All interval witnesses use at most seven element variables, while the divisor can distinguish all fourteen planes. This is a small instance where asymmetry need not be averaged away.",
    "compute": "Use Fano triples 123,145,167,246,257,347,356. These and their complements are the planes of F₇*; all pairs are lines. Give each pair the weight of its unique containing Fano triple and each plane an independent weight. Every pair has k_L=3. Prioritize a<b_123+b_145+b_246+b_167−c_24−c_16, which violates the supermodular inequality obtained by adjoining those four triples in order.",
    "progress_signal": "The seed a=9, all pair weights 1, triple weights 3 and complement weights 4 gives (V,Q(1))=(134,21). Holding a and the planes fixed, switching pair weights between 0 and 1 cannot change Q(1); vary a plane weight or test pair weights at least 2."
  },
  {
    "idea": "Combine the cycle and Hamming-weight searches on Tr₄(AG(m,2)).",
    "why": "They use the same pairs, four-point affine planes and cubic, but impose different symmetries. The Hamming version compresses nefness; the cycle version can distinguish planes that translation symmetry identifies.",
    "compute": "Put n=2^m and k_L=(n−2)/2. In the cycle version weight the edges of the cyclic binary ordering by c and a plane by its number of cycle edges; a<(n−1)c excludes a nef lift. In the Hamming version weight a pair by the weight of its difference u and a plane by the three weights of its nonzero directions. Group ordered direction generators (u,v) by their four coordinate-pattern counts; multinomial multiplicities give exact plane sums after division by six. Use the interval test, averaging within the chosen symmetry only.",
    "progress_signal": "At n=8, a=6 and all plane weights 2, unit weights on cycle edges give (72,10), while unit weights on cube edges give (56,10). These are useful distinct volume checks, not two independent sign signals: line weights 0 and 1 both drop out of Q(1)."
  },
  {
    "idea": "Test the odd-cycle boundary of Tr₄(F₇ ⊕ U₃,₅).",
    "why": "The pentagon forces a specific obstruction to an ambient nef lift, and only three nonzero line types enter the cubic. It is cheaper than an unrestricted search on a free extension.",
    "compute": "On the five-element summand Y give cycle edges weight 2m, diagonals zero and Y weight 5m. Give Fano lines weight u, mixed pairs v, the Fano plane w, and mixed planes weights s,t,z according as they contain a Fano line, cycle edge or diagonal. The plane weights are w,5m and 35 copies each of s,t,z. The nonzero line rows (multiplicity,c_L,k_L,B_L) are (7,u,6,w+5s), (5,2m,8,5m+7t), and (35,v,7,3s+2t+2z).",
    "progress_signal": "For fixed m,u,v,w,s,t,z, intersect the exact cubic sign intervals in a with the interval LP bounds. The known point a=100, m=u=v=1, w=s=t=z=7 has V=953134; it establishes feasibility, not proximity to a sign change."
  },
  {
    "idea": "Lengthen the four Vámos lines by principal extension, rather than adding more two-element legs.",
    "why": "This changes the sizes of the rank-two flats. It is not a duplicate of the sparse paving search, yet the incidence calculation stays bounded as the common block size n grows.",
    "compute": "Use blocks B₁,…,B₄ of size n, with all block unions except 34 special. Give special unions weight b, a whole block plus one element across 34 weight c, and three-block triples weight e; their multiplicities are 5,2n,4n³. For line weights u,v,s,t use rows (multiplicity,weight,k_L,B_L)=(2,u,3,3b),(2,v,n+2,2b+nc),(5n²,s,2n+1,b+2ne),(n²,t,2n+2,2c+2ne). Apply the common LLPP cubic and average flag witnesses under within-block permutations fixing the flag.",
    "progress_signal": "Start at n=3: n=2 merely recovers the four-leg matroid. For fixed heights, retain only integer n with both required signs before generating flag witnesses."
  },
  {
    "idea": "Use the remaining PG(3,q) incidence patterns as a second-stage search: quadric line types or coordinate-flag types.",
    "why": "Unlike merely marking heavy planes in the spread search, these patterns change which lines receive large weights. Their cubic evaluations remain constant-size; nefness is the more expensive step.",
    "compute": "In the geometric indexing, points index rank-three flats. For the elliptic quadric take a=(q²+1)u, point weights (q+1)u on the quadric and v off it, and line weights c_j by intersection size j=0,1,2. The three line counts are q²(q²+1)/2,(q+1)(q²+1),q²(q²+1)/2. Alternatively use coordinate-flag jumps: point type i has count q^(i−1); line type ij has count q^(i+j−3) and B_L=b_i+q b_j. Run exact interval tests only after the cubic screen.",
    "progress_signal": "For each primitive integral direction with V>0, isolate the roots of Q(t) and test whether a negative interval contains a positive integer. A negative real minimum between consecutive integers does not qualify."
  },
  {
    "idea": "Merge the two free-extension proposals into one search on Tr₄(PG(3,2) ⊕ Uₙ,ₙ).",
    "why": "The core weights can be completely asymmetric. This costs more weight parameters than the preceding searches, but neither the cubic degree in n nor the flag LP dimension grows with n.",
    "compute": "A proper flat type (F,j) consists of a core flat and j new elements and has multiplicity C(n,j). For a line type use k_L=n−j+#covers(F) and B_L=(n−j)b_(F,j+1)+Σ_{H covers F}b_(H,j). Substitute into the common cubic. For fixed heights both V and Q(1) have degree at most three in n. In each flag LP retain the 15 core variables, at most three named new elements, and one common variable for the remaining new elements.",
    "progress_signal": "Isolate the integer n≥3 passing both signs before solving any flag LPs. Deletion or contraction alone gives neither the line correction nor a certificate."
  },
  {
    "idea": "Reserve AG(3,2^m) with four marked points at infinity for searches needing both affine and projective incidence types.",
    "why": "The marked path excludes an ambient nef lift independently of the affine weights, but there are more flag types and no supplied equality seed. That makes this a lower-priority exact search.",
    "compute": "For m≥3 adjoin infinity directions e₁,e₂,e₃,e₁+e₂+e₃, give their plane weight 2c and pairs 12,23,34 weight c. Distinguish affine planes by whether their infinity line is binary-defined and affine lines by the number j of binary-defined infinity lines through their direction. For j=3,1,0 the direction counts are 7,7(q−2),(q−2)(q−4); each gives q² affine lines. Use k_L=q+1 and the actual incident plane-weight sums in Q.",
    "progress_signal": "Require positive volume and a negative integer score before constructing the larger interval certificates. In particular retain the interval from an affine point to E; the marked-path obstruction is not itself a nefness test."
  },
  {
    "idea": "Close the fractional-β proposals as positive controls rather than spending search time on them.",
    "why": "The proposed exact Euler polynomials give a sign argument for the entire indicated families, stronger than positive values at a few parameters.",
    "compute": "Let L_x(z^j)=x(x+1)⋯(x+j−1)/j!, with L_x(1)=1. For D=(m/q)β on PG(d,q), the signed score is L_x(∏_{i=1}^d(q^i z−1)), x=m/q. Put h=1/q and μ_j=L_x((z−h)^j). The monomial formula gives μ₀=1, μ₁=x−h and (j+1)μ_{j+1}=[x−h+j(1−2h)]μ_j+jh(1−h)μ_{j−1} for j≥1. Thus every μ_j≥0. Each factor q^i z−1 has nonnegative coefficients in z−h, proving the score nonnegative.",
    "progress_signal": "For the binary principal truncation with D=β/2, use h=x=1/2. Its stated characteristic polynomial replaces the first k−1 factors' product g=∏_{i=1}^{k−1}(2^i z−1) by ∏_{i=1}^{k−1}(2^i z)−g. This difference is also coefficientwise nonnegative in z−1/2. For D=aα+β/2 with a≥1 the supplied binomial sum is already termwise nonnegative. Neither fractional family can furnish the requested counterexample."
  }
]
