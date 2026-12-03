[
  {
    "idea": "1. Exhaust the small cases by anchoring one missing edge in a witness. This merges the broken-P6 and three-block P4 proposals. Start with (k,m)=(4,5), then (6,10), where m=n-s.",
    "why": "This search is complete at each fixed (k,m), not just within a blow-up family. A smallest-s counterexample has no universal vertex: deleting one preserves saturation for s-1 and subtracts n-1 from both edge counts. Every missing pair needs a common s-clique, so a vertex of degree s would have a universal neighborhood. Hence the complement has maximum degree at most m-2.",
    "compute": "Fix a missing edge e and a target in G+e. Enumerate the roles of e (center-center, center-path, or path-path), optional path chords, and adjacencies of the q=m-k unused vertices. Group unmarked centers by their neighborhoods among those q vertices. Each must have a complement neighbor there, so s<=q(m-2)+2. For all searches below, let p_k(m)=sat(m,P_k) from Theorem 2.1 and L_k(X) be the maximum clique size in the common open neighborhood of a non-induced k-vertex path, or -1 if none. The exact certificate is |E(G)|<binom(s,2)+sm+p_k(m) and L_k(G)<s<=min_e L_k(G+e), testing every missing-edge orbit.",
    "progress_signal": "For k=4,m=5 only s=4,5 remain, and the complement must have exactly seven edges. Strict savings require at least seven; after deleting e, at most three complement edges touch the unused vertex and at most three remain on the witness. Exhausting these 9- and 10-vertex cases certifies or excludes the entire first odd boundary."
  },
  {
    "idea": "2. Search a clique, a matching, and five exceptional vertices for k=4; then allow defective clique-to-matching edges. This merges the five-exception, triangle-and-pairs, and four-defect-cycle proposals.",
    "why": "The subfamily with the clique fully joined to the matching starts at equality and has a finite strict-candidate search. The wider family allows a matched endpoint to change center roles when a missing spoke is added.",
    "compute": "Use an s-clique, t disjoint pairs, and h=5 or 3 exceptional vertices, with odd m=2t+h>=5. Let Q count exceptional edges, Y exceptional-to-pair edges, and D missing edges from the clique to the outside. The strict filter is Q+Y-D<(h+3)/2. Start with h=5 and no missing clique-to-pair edges. Each exceptional vertex misses at most six clique vertices: at most four exceptional and two matched vertices can compensate in a common s-clique. Thus D<=30. If D>0 every pair must touch the exceptional set, so t<=Y<=D+3<=33; without universal vertices also s<=D. Test L_4 by marking added endpoints, enumerating exceptional cliques, and taking at most one remaining matching component.",
    "progress_signal": "First exhaust the fully joined subfamily under s<=30 and t<=33. Apply the same edge and witness tests, but not those cutoffs, when allowing defective spokes."
  },
  {
    "idea": "3. Repair the explicit one-edge near miss in the six-hub k=6 family.",
    "why": "There is a concrete starting point at the admissible threshold: s=4, m=10, 54 edges against 55. Its failure is localized: two hubs on the four-vertex side of K_{2,4} lack a common K4.",
    "compute": "Use an s-clique A, six hubs B, and independent twins seeing all of A and a one- or two-hub set T. Enumerate hub edges, the multiplicities c_S of clique vertices missing hub set S, and twin counts t_T. Keep only e(B)-6-sum_S |S|c_S+sum_T (|T|-1)t_T+floor(m/10)<0. Reject any missing pair without a common s-clique before computing L_6. For containment, cap each twin type at nine: two marked endpoints, six path positions, and at most one further center twin. Use uncapped counts for the edge filter.",
    "progress_signal": "A strict-budget template passing every common-clique test improves on the 54-edge seed. It becomes a certificate only if the original graph is target-free and every missing-edge type passes L_6 after insertion."
  },
  {
    "idea": "4. Test an (s+2)-clique over a labeled forest, starting with single trees that save exactly one edge for k>=6.",
    "why": "The budget can be met before searching for saturation, and the omission masks are provably small. For a missing forest-to-clique edge at x, its common s-clique uses at most one forest neighbor of x, since those neighbors are independent. Thus x misses at most three clique vertices.",
    "compute": "Let h be the forest order, c its component count, and D the sum of omitted clique neighbors. With m=h+2, the exact saving is D-2h+c+1-floor(m/a_k). Start with c=1, two omissions per vertex, and a_k<=m<2a_k. In G or G+e enumerate the forest portion A of a center: it is a clique of size j<=3. Omit exactly j+2 core vertices to complete the center, then test its common neighborhood for P_k. That neighborhood is a forest plus at most one edge and at most five core vertices, so an exact longest-path test is available.",
    "progress_signal": "At k=6, start with eight-vertex trees and omission masks covering the core. Every such parameter already has saving one; only the common-clique and saturation tests remain."
  },
  {
    "idea": "5. Perturb a clique core over repeated path-saturated tree blocks: double-stars for k=5 and ten-vertex trees for k=6.",
    "why": "These blocks start at the correct edge increment. The six-vertex double-star with two leaves per hub costs five edges; the ten-vertex tree with three children and two leaves per child costs nine. Repetition can be tested without expanding every copy.",
    "compute": "For k=5 use a core whose complement is a star forest, with separate masks toward the two hubs and their leaf sets. For k=6 use an s-clique plus four uniform core bags, with a core neighborhood N_i for each tree position. Count core, spoke, and tree edges separately; compare with p_5(m)=ceil((5m-4)/6) or p_6(m)=m-floor(m/10). For L_k retain the at most two copies marked by e and k+1 further copies per type: the path uses at most k, and the remaining center meets at most one. For k=6 with at least two identical copies, common-clique tests force |N_i|>=s, so increasing the copy count cannot improve the edge excess.",
    "progress_signal": "For a fixed viable ten-vertex template, testing copy counts 1 through 9 suffices even for the budget comparison. For double-stars, prioritize core masks that give a strict saving at the first few copy counts."
  },
  {
    "idea": "6. Search four clique classes partially attached to a five-bag cycle for k=4 and odd m.",
    "why": "Deleting any rim bag leaves a P4 through the other four. This gives five alternative path supports, while the exact insertion tests use at most eleven classes.",
    "compute": "Use a clique of size s+d, 0<=d<=3, split into four mask classes. Let R be total rim size, H the rim edge count, D the number of omitted spokes, and m=R+d. Keep only D>H+dR+binom(d,2)-(m+3)/2. For L_4 enumerate four-position class words with distinct-vertex capacities, then take a maximum-weight clique among classes adjacent to every path position. Split the endpoints of each representative missing edge into singleton classes before retesting.",
    "progress_signal": "A strict-budget mask pattern must work for all three kinds of defect it realizes: missing spokes, missing interbag edges, and missing edges inside independent bags."
  },
  {
    "idea": "7. Merge the two joined-factor proposals as a partial clique over two completely joined cluster graphs, with up to four distinguished vertices.",
    "why": "This retains both the cluster-block construction and the join of perturbed clique-matching factors. A repaired edge can let a center use two previously incompatible endpoints, while the other side still supplies a whole clique block.",
    "compute": "Start with odd m and k=4. Without distinguished vertices and with an s-vertex core, the strict filter is |X||Y|+sum_blocks binom(|B|,2)-D<(m+3)/2, where D counts missing spokes. With distinguished vertices, count their incident edges directly. For each path, enumerate the distinguished part of its center and the occupied core mask classes. Add all eligible core vertices in those classes and the largest eligible block intersection on each side. Treat inserted endpoints as distinguished; this preserves the calculation after every insertion.",
    "progress_signal": "Start with matching and singleton blocks, where the edge filter is cheapest. Enlarge blocks only for profiles that retain a common s-clique at every missing pair."
  },
  {
    "idea": "8. Combine the path- and cycle-complement blow-ups into one weighted-bag search, beginning with the saturated even-cycle seed for k=4.",
    "why": "For F=complement(G), let h(F) be the largest retained order whose nonisolated edges embed in P4. Then h(C_{2r})=r+1 and h(C_{2r}-e)=r+2 for every edge. Thus r>=6 gives a verified saturated seed at s=r-2. Weighting consecutive bags can increase the missing-edge count, but must preserve this jump.",
    "compute": "Compute h(F)=max_S (|S|+alpha(F-N[S])) over sets of at most four vertices inducing a subgraph of P4. Set s=h(F)-3 and require h(F-e)=h(F)+1 for every edge orbit and |E(F)|>binom(m,2)-p_4(m). For path or cycle bag templates, compute the residual independence number by weighted independent set on the index path or cycle; condition on the two repaired endpoints first. The same template search accommodates empty sites, short path-forest bags, the extra independent host pair, and the six-cycle with pendant bags. For k other than four, use L_k rather than h.",
    "progress_signal": "Prioritize weight changes that preserve every one-edge jump. A weighted seed that merely increases |E(F)| is not evidence against the conjecture."
  },
  {
    "idea": "9. Combine interval-labeled and pair-labeled path forests as disjointness-bag searches for k=4.",
    "why": "They share an exact inexpensive center oracle and complementary starting points: P3 plus a matching is one edge below the odd-order path bound but fails when its P3 is closed; the pair-label family also contains the equality construction K_s joined to a triangle plus a matching.",
    "compute": "Join two bags exactly when their labels are disjoint. In a path's common neighborhood W, weight each label by the clique number of its surviving bag. The center maximum is weighted interval scheduling for interval labels and maximum-weight matching for two-element labels. After inserting xy, if both endpoints lie in W, also test 2+omega(G[W intersect N_G(x) intersect N_G(y)]). Use original multiplicities for the edge count and enumerate only marked path/component patterns for L_4.",
    "progress_signal": "Look first for a strict-budget label change that repairs the P3-closing edge without creating a target beforehand; then check every other missing-edge orbit."
  },
  {
    "idea": "10. Test joins whose complements are disjoint unions of weighted five-cycles by a component dynamic program.",
    "why": "Unlike a disconnected host, a disconnected complement allows paths and centers to use several components. This gives a distinct way to vary the center after insertion, with one table reusable across repeated components.",
    "compute": "In each complement five-cycle use one clique bag and four independent bags, joining consecutive bags. Count complement edges by adjacent size products plus the internal clique edges. For each component and subset of the k path positions, enumerate assignments within capacity: consecutive positions assigned there must be nonadjacent in the complement. Remove assigned vertices and their complement neighbors and maximize the residual independence number. Maximize the sum of table entries over partitions of path positions among components. Repeat after deleting one representative complement edge of each type. At most k untouched repeated components receive nonempty position sets.",
    "progress_signal": "Start with two components and small k, since the table is exponential in k. Retain only parameters with |E(complement(G))|>binom(m,2)-p_k(m) whose center maximum crosses s after every representative deletion."
  }
]
