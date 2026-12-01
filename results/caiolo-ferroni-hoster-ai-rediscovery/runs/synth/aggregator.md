[
  {
    "id": "F1",
    "idea": "Add two intersecting generic line pencils to a rank-six quadratic restriction. Start over F_q, q=3,5, retaining the zero and square values of Q=x1x2+x3x4+x5²−δx6² in PG(5,q). Use carriers L1=⟨e1,e3⟩ and L2=⟨e1,e3+ηe4⟩, η nonsquare; add m,n≥2 generic points using independent indeterminates. Also test the F5 two-form mask (v·v+w·w)(u·u−v·v)≠0 with carriers ⟨e1,e2⟩ and ⟨e1+2e2,e5⟩.",
    "why": "Best first test: four small-rank computations determine an unbounded two-parameter family. The first core makes one carrier full and the other almost empty; the second makes both invisible. These probe different closure interactions. The reported evidence still favors the conjecture; none of the proposals supplies a counterexample.",
    "compute": "For old flat span U and label counts c_i, use rank min_I(dim(U+Σ_{i∈I}L_i)+Σ_{i∉I}c_i). Keep states closed under every single-element addition; each carrier count is zero, one or full. Count nested states with binomial label multiplicities and apply the dual Chow flag formula. A flag distinguishes at most one label per carrier, so the four evaluations on {2,3}² determine G(t)=A+Bt+Ct² bilinearly in m,n. Use these corners rather than extrapolating from an empty invisible carrier.",
    "progress_signal": "At fixed n, isolate the negative intervals of B²−4AC exactly and check them for integers m≥2. A negative value gives both the certificate and the exact polynomial H*(x)=A(1+x)^5+Bx(1+x)^3+Cx²(1+x).",
    "from": ["0", "1", "3", "4", "6", "7", "9"]
  },
  {
    "id": "F2",
    "idea": "Use seven unit columns and four groups of generic columns with supports {1,5}, {1,2,4}, {1,2,4,5,6}, {2,3,6,7}, of sizes m,a,b,h respectively. Test (m,a,b)=(3k,k,4k) with h=1 and h=k, then vary b independently.",
    "why": "Two reportedly incompatible flag profiles occur in one rank-seven matroid. Matching rank counts all the other flags they force, rather than assigning the two desired flags arbitrary weights. The test needs neither finite-field geometry nor high-degree root isolation.",
    "compute": "For selected columns X, rank is min over T⊆[7] of |T| plus the number of columns in X whose support is not contained in T. Enumerate the unit subset and four counts; each count is full or below its support size. Filter by single-column closure and count nested types with products of binomials. Once group sizes reach their support sizes, flag counts have individual degrees at most (1,2,4,3), giving exact interpolation on the proposed rays.",
    "progress_signal": "Find an integer parameter where the actual gamma cubic has negative discriminant. Report that discriminant and H*(x)=(1+x)^6G(x/(1+x)²). The small flag-profile match is only a calibration.",
    "from": ["10"]
  },
  {
    "id": "F3",
    "idea": "Glue a quadratic core to an affine row arrangement along a full projective line. First use the rank-five F5 core Q=x1x2+x3x4+x5² zero or square, completing L=⟨e1,e2⟩. Glue b rows of AG(2,Q') with six marked directions at infinity to L; identify the row direction with [e1], [e1+e2] or [e1+2e2]. The second variant uses a rank-six polar core with a full line and truncates the connection to rank six.",
    "why": "Moving the distinguished direction changes which core flags meet a long row without changing either component's polynomial. Modularity of the full line in the core makes the connection valid even across different characteristics.",
    "compute": "Enumerate pairs of component flats with the same trace I on L, ordered componentwise, of rank r(F)+r(J)−r(I). In the truncation keep ranks below six and add the top. With q+1 marked directions there are b row lines, qQ' marked transverse lines and Q'(Q'−q) unmarked transverse lines. A grid flag chooses at most one point and one line, so gamma coefficients have degree ≤1 in b and ≤2 in Q'. For the F5 core use b=2,3 and Q'=7,11,13.",
    "progress_signal": "Six evaluations per alignment give the whole gamma quadratic. At each admissible prime power Q', minimize its discriminant over integer 2≤b≤Q' using the endpoints and integers adjoining any interior quadratic minimum. Strict negativity certifies the reconstructed rank-six H*.",
    "from": ["2", "5"]
  },
  {
    "id": "F4",
    "idea": "On the rank-six F61 core Q=x1²+⋯+x5²+2x6² zero or square, keep each column (p,0). Add m generic-height copies per singular point and n per nonzero-square point, with a different indeterminate for every copy, then truncate to rank six; m,n≥1.",
    "why": "This directly perturbs the core with reported ratio 4AC/B²≈0.7894. Both populations compete for one extra dimension. Once that dimension is spanned, adding copies no longer creates separate choices above the flat.",
    "compute": "An untipped proper flat has an old trace spanning U and s labels independent modulo U; its restriction is the old restriction plus s coloops. Put w(V)=m·#singular(V)+n·#square(V). Count the labels by summing ∏(w(V_i)−w(V_{i−1}))/s! over dimension-one chains starting at U. Tipped proper flats contain all columns over a nonzero core flat W and have rank dim W+1. Count core subspace chains by quadratic-space type before applying the flat recursion. Since s≤5, gamma coefficients have total parameter degree ≤5.",
    "progress_signal": "Isolate the negative intervals of the degree-at-most-ten gamma discriminant first on (m,n)=(s,1),(1,s),(s,s). An admissible integer in such an interval gives an exact rank-six polynomial and a negative-discriminant certificate.",
    "from": ["11"]
  },
  {
    "id": "F5",
    "idea": "Test duals of parallel expansions across a small incidence switch. First weight the rank-three directions e1,e2,e3,e1−e2,e2−e3,e1−s e3 by (m,5,5,h,h,h), with s=1,2 and h=2,3. Variants use several private generic points per triangle side, or weight the three points of the relaxed line in the Fano/non-Fano pair. A higher-rank control series-stretches the 16-point binary evaluation seed with rows 1,y1,…,y4,y1y2,y1y3,y1y4,y2y3, versus replacing y2y3 by y3y4.",
    "why": "The triangle switch changes a transversal dependence while preserving the three heavy side sizes. Dualizing turns the multiplicities into series classes rather than simplification artifacts. On the asymmetric triangle ray only one count dimension grows. The evaluation switch instead changes a four-point circuit–cocircuit into an independent set.",
    "compute": "For M dual to a parallel expansion of N with capacities w, a subset with counts f has rank Σf_i−r(N)+r_N({i:f_i<w_i}). For series stretching use the dual of the displayed seed as N. Keep exactly the count vectors for which every available increment raises rank. Above f, a flat type g has multiplicity ∏binom(w_i−f_i,g_i−f_i). Apply the upper-interval recursion; for the evaluation pair start with three extra elements placed inside versus across {y1=y2=1}.",
    "progress_signal": "Compare the switched polynomials at fixed multiplicities, but certify an individual H*, not their difference: for S=H*/gcd(H*,H*′), give exact Sturm variations with V(−∞)−V(+∞)<deg S, or isolate a positive root.",
    "from": ["2", "3", "8", "9"]
  },
  {
    "id": "F6",
    "idea": "Over F2 take a 12-circuit C and every (c,w) for c∈C, w∈K=F2^192. Add s≥2 columns (0,p+T_i q) on a previously empty kernel line L=⟨p,q⟩, with independent T_i.",
    "why": "This gives an integer parameter at exactly the rank where adjacent gamma-root magnitudes reportedly differed by a factor below 1.0067. Unlike increasing the fiber dimension, it moves the polynomial in a single computable pencil.",
    "compute": "Index nonempty old flats by circuit-flat span U, kernel J, and a graph map U→K/J. Track j=dim J and c=dim(J∩L). For a specified lower U' and kernel dimensions b,h, the multiplicity is [c choose h]₂[j−c choose b−h]₂·2^((c−h)(b−h)+dim(U')(j−b)), with Gaussian binomials. At c=0 permit no label or one; at c=1 none; at c=2 all. Include the pure line and its atoms. Flag counts give G_s=G_2+(s−2)(G_3−G_2).",
    "progress_signal": "After checking fixed factors, isolate degree-drop and multiple-root parameters of the pencil. Test integer representatives between breakpoints and each integral breakpoint. A square-free Sturm deficit on the reconstructed H* counts; a tighter gap does not.",
    "from": ["2", "8", "10"]
  },
  {
    "id": "F7",
    "idea": "Use one additive gain coordinate and a tip p over the graph with two hubs, N leaves, all spokes, and all leaf pairs except ab. First put all F_q gains on spokes and zero on leaf edges. Compare the reverse construction: zero on spokes and either all nonzero field gains or m independent generic gains per leaf edge. Start at N=73.",
    "why": "In the first construction both incompatible graphic endpoints occur as hyperplane restrictions. The sparse endpoint has multiplicity q((q)_N+(q)_{N−1}), with falling factorials: a,b may share a potential. The dense endpoint has multiplicity q². These are not polynomial mixture weights; the intermediate hyperplanes must also be counted. In the reverse construction the dense endpoint is a contraction.",
    "compute": "Tipped flats are connected partitions. Untipped field-gain flats carry block potentials modulo translation and must have connected retained edges in each block. In the all-spoke-gains model a coarsening has q^(Σ(t_B−1)) lifts, summed in the exponent over new hub blocks containing t_B old blocks. Group ordinary leaves by symmetry, keeping u,v,a,b marked. For generic leaf gains, an untipped flat is a spoke flat plus a forest after contraction; count each forest component by a Laplacian minor and weight j edges by m^j. Use these incidences in the flat recursion.",
    "progress_signal": "Test q=73,79 in the first model and m=1 in the generic model before interpolating. A hit needs the exact H* and a square-free Sturm deficit at an actual prime power or integer multiplicity, not at a formal endpoint weight.",
    "from": ["0", "3", "4", "7", "8"]
  },
  {
    "id": "F8",
    "idea": "Take full finite-field fibers (b,w), w∈K, over a circuit or a 16-point evaluation seed, and add a finite-field configuration vertically in K. At the binary (12,192) circuit benchmark compare PG(H) minus PG(Z), two disjoint projective subspaces, or fibers over the evaluations (1,y1,…,y4,y1y2,y1y3,Q) with Q=y1y4 versus y2y3. Also interchange roles: use those evaluations as the base and one subspace as the vertical decoration.",
    "why": "These proposals share one exact test: nonvertical upper intervals are independent of the decoration. The evaluation pair is especially informative because it can change vertical flag counts at fixed rank and point count. This differs from F6, whose transcendental points can create additional mixed spans.",
    "compute": "A nonvertical flat has projected base span U, kernel J of dimension j, and a map U→K/J. For each fixed projected superflat U', the multiplicity at kernel dimension e is [k−j choose e−j]_q·q^((dim U'−dim U)(k−e)). The same formula gives the first nonvertical step above a vertical j-flat by taking U=0. Purely vertical transitions are exactly those of the decoration: use Gaussian counts for subspaces, their products for disjoint components, or the same fiber formula recursively for evaluation fibers.",
    "progress_signal": "Reuse the nonvertical interval polynomials across all decorations. Test asymmetric and balanced subspace dimensions and matched evaluation pairs. Report an explicit decoration and square-free Sturm deficit on its exact H*, not merely a difference between the paired polynomials.",
    "from": ["4", "5", "6", "9", "11"]
  },
  {
    "id": "F9",
    "idea": "Modify either 75-vertex graphic endpoint inside one marked rank-three span. Write d1=e_u−e_v, d2=e_a−e_b, d3=e_u−e_a. First add generic points on ⟨d1,d2⟩ and ⟨d3,d2⟩. For a balanced-triple variant put v_i=T_i d_i and take v1−ζ^jv2, v2−ζ^jv3, v1−c_jv3 for 0≤j<m, where ζ is primitive of order m and c_j=ζ^j for j<k, 2ζ^j otherwise.",
    "why": "The two-line test needs only four seed polynomials per endpoint. The three-line variant changes exactly mk transversal triples without changing the three side sizes. Both are realizable changes at the rank of the reported bad formal mixture.",
    "compute": "Group graphic flats by connected partitions with u,v,a,b marked and the other vertices interchangeable. For two generic lines use the rank minimum and four-corner interpolation of F1. For the three-line variant enumerate the rank-three arrangement flats. Modulo an old span, the added rank is the largest |I| for which the projected d_i columns indexed by I and the corresponding rows of an arrangement basis are both independent; the independent T_i prevent minor cancellation. Filter closed pairs and count flags.",
    "progress_signal": "Search integer rays in the two pencil sizes or compare k=0,…,m at fixed m≥3. A changed separator identifies a polynomial to inspect; only its exact H* and a certified root-count failure establish a hit.",
    "from": ["5", "11"]
  },
  {
    "id": "F10",
    "idea": "Split a binary 12-cycle into two six-edge paths. Give every cycle edge its full K=F2^192 fiber, but give the shared chord only a subspace D≤K of offsets. Compare dim D=0,191,192 with chord deletion; then vary the path split. Full fibers over general three-path theta graphs are the companion variant.",
    "why": "The chord introduces two proper circuits sharing an edge while preserving the crowded control's rank. A single chord point, a full chord fiber and deletion are three different tests. This changes projected dependencies, not just vertical flag prefixes.",
    "compute": "Track projection X, kernel J, j=dim J, a=dim(J∩D), and whether the chord is visible. Enumerate projections by path edge counts and graphic closure. For Y≤X and a subkernel of dimensions j',a', the graph-map lifts number 2^((j−j')dim Y). If the upper chord is visible and its direction lies in Y, exactly 2^((j−j')(dim Y−1)+a−a') retain it. Count subkernels by Gaussian binomials as in F6. Require visible directions to span Y; a chord-only flat also needs its kernel inside D. Count the bottom once.",
    "progress_signal": "Compare the square-free root counts for deletion, a single chord point and a full fiber before sweeping intermediate dimensions. Reconstruct any failing H* from rank-selected flags and give its exact Sturm variations.",
    "from": ["0", "1", "7"]
  },
  {
    "id": "F11",
    "idea": "Thicken terminal stars multiplicatively. On n=73 leaves take a clique of size s missing edge 12 and otherwise isolates. Use normals of y_i=0, y_i=y_j on clique edges, and y_i=ωv with ω ranging over p-th roots on clique leaves and q-th roots on isolates. A related split-graph variant uses all g gains on every edge of a clique joined to an independent set, with coordinate columns on a chosen marked subset.",
    "why": "Independent gain orders change how many flats attach each leaf population to a terminal without changing rank. Unlike adding parallel graph edges, this changes the lattice. It is cheaper to vary gain orders than to enumerate the resulting arrangements.",
    "compute": "For the star model partition free leaves into connected blocks. With v free, each assigned clique leaf has p+1 choices and each assigned isolate q+1; with v forced to zero all assigned leaves are zero. Track whether v=0 is available in the contraction. For the all-gains split graph, enumerate zero sets Z whose isolated vertices are marked, then connected partitions π outside Z with multiplicity g^(|V−Z|−|π|). Aggregate by clique, independent and marked counts and recurse on quotient flats.",
    "progress_signal": "Start with s=3,36,72 and (p,q)=(t,2),(2,t),(t,t²). Require integer gain orders, the exact polynomial and a square-free Sturm deficit; movement past a graphic endpoint separator is only a screening signal.",
    "from": ["1", "10"]
  },
  {
    "id": "F12",
    "idea": "Use the cycle matroid of K2,2 on named pairs {u,v},{p,q}, with a independent vertices adjacent only to u,v, b independent vertices adjacent only to p,q, and a c-clique adjacent to all four terminals. Put no edges between added classes. Test a,b≥1 and a+b+c=71.",
    "why": "This is the purely graphic low-cost control. Its boundary faces reproduce a reported unsuccessful interpolation, but the interior has two sparse neighborhoods that respond differently to contraction. Only the interior merits new search effort.",
    "compute": "Enumerate connected partitions by first partitioning the four named vertices. Allocate each twin class to named blocks by binomial or multinomial counts; leftover independent vertices stay singletons and leftover clique vertices partition with Stirling counts. Reject disconnected blocks and retain actual quotient adjacencies. For each nondiscrete partition π of quotient Q use rank jump j=|V(Q)|−|π| in H(Q)=(−x)^r+Σπ(−1)^(j+1)(1+⋯+x^j)H(Q/π), with one-vertex value 1.",
    "progress_signal": "Use the symmetry a↔b and prioritize interior splits with a changed root count at the reported rational separator. A counterexample requires a specific split, its exact H*, and a square-free Sturm certificate on that polynomial.",
    "from": ["6"]
  }
]
