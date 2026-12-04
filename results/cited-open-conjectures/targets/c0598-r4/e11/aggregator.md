[
  {
    "idea": "Search the first unresolved gateway splits, (5,2) and (4,3), at the forced six-cycle position.",
    "why": "This targets the closest gap in the log: six exclusives cleared, but seven remain unresolved. On the cycle 0,1,2,3,4,5, with v=2, x=1, y=3 and robber 5, the edge 5–4 proves that y touches the robber's actual component. The existing evidence favors the conjecture; no counterexample is certified.",
    "compute": "Search orders 19–26 first, then 27–32. Let H be the component of G−N[v] containing 5, require |H|≥12 and Δ≤n−13, and maximize |M_x| among gateways, where M_z=N(z)∩H. Require the prescribed exclusive sizes and at least three distinct gateway masks touching zero-mask vertices, meeting both {9,18,36,21,42} and its complement. Forbid every induced P6. Here and below, the exact W_h test starts every h-cop multiset row at V−N[C] and deletes r if some legal simultaneous move C→D has N[r]∩W_h(D)=∅. Iterate to stability with passes, repeated cops and unrestricted moves.",
    "progress_signal": "Record the smallest completion where 5 survives the third deletion round, then whether it survives to stability. A counterexample requires an explicit connected graph, an exact zero induced-path count, and nonempty stable rows for every initial placement—not just (1,2,3)."
  },
  {
    "idea": "Realize seven exclusives over the disjoint-edge graph of K₂,₂,₂, screening individual gateways before combining them.",
    "why": "This starts from a component with measured two-cop gateway failures. It tests whether distinguishing old twins or adding private neighbors can defeat the known guard-release move, rather than retesting the defeated star itself.",
    "compute": "First double each of the 12 core vertices into false twins and add v with four gateways, giving 29 vertices. Screen the 3^12 single-gateway masks up to twin swaps for P6s and confined two-cop clearance; restore relative twin alignments when combining masks into a (4,3) split. Alternatively, keep the core undoubled, give x,y the same four-edge star there, and add four x-private, three y-private and up to six shared or neutral vertices. In both templates track the touched component, forbid induced P6s, and run W_3 on the whole completion.",
    "progress_signal": "A useful survivor has a safe robber in the touched component and a reply to every immediate release from (v,x,x), including replies outside H. If none survives, report which mask or release filter exhausted each template."
  },
  {
    "idea": "Search cyclic clique layers, starting with the 194,580 four-layer block multisets before freeing the difference masks.",
    "why": "The block subfamily is inexpensive and is not the exhausted intersection-size construction. More generally, m cliques give c≤m, so at k=m+2 an all-placement win against m−1 cops determines c=m exactly.",
    "compute": "For the first pass choose four translation classes of 3- or 4-subsets B_i of Z/11, joining translates in different layers iff disjoint. Then use independent directed difference masks D_ij=−D_ji, starting with four layers modulo 5–9 and later five modulo 11. Reject if one cop in each of m−1 layers can cover the omitted layer. For four layers pin a nondominating cycle of layer order A,A,B,B,C,C with a missed vertex in D. Enumerate induced P_(m+2) exactly: each used layer forms one consecutive block of length one or two, and translation fixes the first coordinate at zero. Run W_(m−1) on connected survivors.",
    "progress_signal": "Count separately the mask orbits passing the domination filter and the exact path test. A path-free board with no dominating (m−1)-set merits the game computation; it is not itself a violation."
  },
  {
    "idea": "At k=7, test the two finite five-clique Hoffman–Singleton constructions before broad chord searches.",
    "why": "The color-completion family destroys every original induced P7 by a repeated-color chord. The independent matching switches are not the cut switches already excluded. Both have a five-clique cover and a precise target, c=5.",
    "compute": "In the standard F5 rows with cross edges p(i,j)–q(h,j+ih), enumerate f with f(0)=0 and choose g(h) outside {f(i)−ih:i∈F5}. Complete the color classes j+f(i) and l+g(h) to cliques, starting with f(i)=i², g(h)=h²+2. Separately, make each row pair A_i∪B_i a clique and choose matching or complementary matching independently for each of the 20 ordered cross-row pairs A_i,B_h. Reject dominating four-sets and enumerate induced P7s in the edited graph, not the seed; run W_4 on survivors.",
    "progress_signal": "For color completions, every surviving P7 witness must use at least two new clique edges. For the 20-bit family, each path witness eliminates every matrix agreeing on its used bits. Report whether either finite family leaves a path-free graph for W_4."
  },
  {
    "idea": "Use rank-six symplectic point selections, testing both the forced-cycle and split-gateway roots with the same binary obstruction table.",
    "why": "Rank six permits a gateway to reach a vertex missed by the cycle. Over F₂, all forbidden P6s can still be tabulated once, so path-freeness need not be rediscovered for every selection.",
    "compute": "With adjacency given by nonzero pairing, forbid the 725,760 unordered binary path bases: an induced P6 has nonsingular path Gram matrix, and reversal is its only nonidentity automorphism. First plant the cycle (e1,f1+f2,e2,f2,e1+e2,f1+e3), its unique possible zero-mask point z=e3, and its mask-42 neighbor e2+f3; require mixed gateways at z. For the split search use F₂⁶=U⊥⟨a,b⟩, v=a, core points u+ta and gateways g+sa+b, including x=b and y=e+b for nonzero e∈U. Require a touched (5,2) or (4,3) split. A larger-field follow-on selects 20–32 ternary projective points of support at most three, checking induced paths directly. Run W_3 on connected selections.",
    "progress_signal": "Separate failure to realize the mixed masks or seven exclusives from clearance by three cops. Save the selected vectors for any stable rooted survivor so the unrestricted rows can be checked independently."
  },
  {
    "idea": "Glue KG(7,2) and Graph II along their specified induced C6 and solve only for cross edges.",
    "why": "Both seeds are already P6-free. The Kneser vertex ab misses the whole cycle, while Graph II vertex 6 supplies the reply to the pincer. Joining 6 to ab tests a specific escape neither seed supplied alone.",
    "compute": "Identify a1,b2,a3,b1,a2,b3 with cycle vertices 0 through 5, force 6–ab, and vary the remaining 164 cross edges. Require every triple dominating either seed to miss a vertex of the other seed. Generate induced-P6 constraints only for sets meeting both exclusive sides; independently check all 906,192 six-sets of a surviving 32-vertex completion, then run W_3.",
    "progress_signal": "The first milestone is a P6-free completion that breaks every seed dominating triple simultaneously. Then test whether the escape through 6 persists after the cops leave the pincer."
  },
  {
    "idea": "Search cut-switched induced restrictions using one exact cut-parity test for both signed pairs and symplectic points.",
    "why": "The signed-pair model fixes a seven-exclusive split with jointly realizable adjacencies. The symplectic model breaks the domination argument that rules out merely deleting points from rank four.",
    "compute": "For signed pairs from [12], use disjointness as base adjacency, add a negative pair on fresh labels as v, and take negative x={2,3}, y={1,3}. Retain positive {1,2}; prescribe the private pairs {2,j} for j=4,…,7 and {1,i} for i=4,…,6, with no other private pairs. For the symplectic model, label each of the 40 projective points of F₃⁴ omitted, plus or minus, using nonorthogonality as base adjacency. In either model forbid exactly those retained ordered sextuples for which base_edge(i,j) XOR sign(i) XOR sign(j) equals [j=i+1] on all 15 pairs. Reject disconnected graphs and dominating triples, then run W_3.",
    "progress_signal": "For signed pairs, require the robber's component to be touched, not merely the right exclusive counts. For symplectic points, look first for a path-free signed restriction with domination number at least four."
  },
  {
    "idea": "Add Hoffman–Singleton chords in stages, using a local evasion certificate when available and W_4 otherwise.",
    "why": "Adding chords preserves original robber moves but also adds cop moves. An explicit safe-neighbor test measures which escapes survive; the seed's girth bound alone does not.",
    "compute": "Start with the 877² pairs of translated partitions of the seven neighbors of p₀ and q₀ in the parabola model, completing each block. Broaden to the 210 nonedge-orbit bits under simultaneous row translation, or to 50 center bits that complete selected original neighborhoods. Lazily forbid each induced P7 using all 21 pair statuses so newly created paths are covered. On a path-free model test whether, for every r and every four-set D avoiding r, an original neighbor of r lies outside N_G[D]. If not, run W_4 rather than rejecting the model.",
    "progress_signal": "A reply table passing the local test certifies both a safe start and indefinite evasion. Otherwise distinguish path-free models that lose only this stronger test from those actually cleared at the unrestricted fixed point."
  },
  {
    "idea": "Delete one perfect matching from every nondegenerate projective line in the rank-four ternary symplectic graph.",
    "why": "Unlike point deletion, this edit guarantees that no triple dominates. Its cost and uncertainty lie in whether any of the 3^90 matching assignments avoids induced P6s.",
    "compute": "Use one three-valued variable for each of the 90 nondegenerate lines. Each original edge belongs to exactly one line. Whenever an edited graph contains an induced P6, forbid the joint assignment that retains its five path edges and deletes every original chord on those six vertices. For each connected path-free solution run W_3.",
    "progress_signal": "A path-free matching assignment is already a meaningful milestone because domination is settled by construction. Only the line choices together with all-placement evasion rows would certify a counterexample."
  }
]
