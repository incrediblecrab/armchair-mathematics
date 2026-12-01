[
  {
    "id": "H1",
    "idea": "Keep one rank-6 hyperplane contribution fixed while changing the other hyperplanes by extensions outside it.",
    "why": "The evidence favors the conjecture, but the proposed cut −1/6 already fails locally. In the Boolean matroid on 1<⋯<6, take H={1,2,3,4,6}. A contributing chain must add 6 and then 5 last, giving S_H=t(1+8t). Thus 36S_H(−1/6)=2, whereas the full G=1+52t+136t² gives −140 after the same scaling.",
    "compute": "Screen simple rank-5 matroids N on at most eight points and proper flats K. Put K before the least outsider p and N\\K after it. For U⊆[4], count flags of proper nonempty flats at ranks U whose last flat X satisfies X∨K<N (X=0 for the empty flag). Subset Möbius inversion gives h_K; then S_N=Σ h_K([4]\\S)t^|S| over stable S⊆[4]. The join test works because the increasing tail from X reaches N before p exactly when X∨K=N. Keep three distinct N with largest S_N(−1/6)/S_N(1) among nonzero contributions. Start from N plus a coloop p; freely add 0–2 points on each of two distinct lines cl(p,h), h∈N, placing new points last. Compute every resulting full G.",
    "progress_signal": "For one ordered matroid, disjoint negative-sign regions with no cut common to all nonzero S_H would defeat the strict-separator strategy. Only a negative discriminant of the full G=A+Bt+Ct² is a counterexample; report the extension and H*=A(1+x)^5+Bx(1+x)^3+Cx²(1+x)."
  },
  {
    "id": "H2",
    "idea": "Relax independently chosen circuit-hyperplanes of a tipped binary spike. Exponentially many choices reduce to one integer parameter.",
    "why": "In rank r, take binary columns u=Σe_i and the pairs {e_i,e_i+u}. A transversal choosing an odd number of shifted columns is a circuit-hyperplane. Any subset of these can be relaxed while the spike's triangles remain. This changes top-rank flags without removing the low-rank dependencies that distinguish the family from paving matroids.",
    "compute": "For r=7,…,12 compute the unrelaxed G₀ by flat-orbit recursion using leg permutations and even sets of leg swaps. Compute D_r=G(U_{r,r+1})−G(U_{r−1,r}⊕U_{1,1}). Each relaxation has exactly this increment: it replaces one circuit-hyperplane by its r subsets of size r−1 as hyperplanes, leaving lower flats unchanged. Hence test G_k=G₀+kD_r for every integer 0≤k≤2^(r−1). Use Sturm counts on Q_k=G_k/gcd(G_k,G_k′).",
    "progress_signal": "Fewer than deg Q_k negative roots certifies a nonreal pair, since G_k has positive constant and nonnegative coefficients. Specify the first k odd transversals in lexicographic order, expand H* exactly, and give the Sturm variations. If every k passes, the exclusion covers every relaxation subset in those ranks, not just the sampled labelings."
  },
  {
    "id": "H3",
    "idea": "Test high-rank cographic matroids of K_{3,m} with extra edges among its three hubs.",
    "why": "Every degree-three vertex gives a three-element circuit in the cographic matroid. Yet flags of flats distinguish cycle supports using only two hubs from those using all three. Increasing m changes the relative counts of these flags and raises the rank by two, testing root collisions beyond the quadratic and cubic cases.",
    "compute": "For m=4,…,10 add a hub graph T equal to the empty graph, one edge, a two-edge path, or a triangle. The cographic rank is r=2m−2+|T|. Its flats are complements of bridgeless edge sets C, ordered by reverse inclusion. Encode C by its hub-edge mask and the counts of right vertices with incident masks ∅, AB, AC, BC, ABC; discard profiles whose representative has a bridge. For a fixed representative, count cyclic supersets by multinomially distributing each mask among its allowed supersets. Use these multiplicities in Propositions 4.6–4.7 to compute the full H* and G without enumerating labeled flats.",
    "progress_signal": "Give (m,T), the integer coefficients of H*, and a squarefree Sturm count for G. If all roots are negative, test whether G_m and G_{m+1} interlace for fixed T: a failure identifies where to vary the hub graph, but is not itself a counterexample."
  }
]
