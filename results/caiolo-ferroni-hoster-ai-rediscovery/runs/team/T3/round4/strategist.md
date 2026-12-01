[
  {
    "id": "H1",
    "idea": "Test two incident long lines in Tr₆((PG(5,q) minus p) ⊕ U_{m,m} ⊕ T), for q = 11, 31, 127. Here T consists of lines of sizes k+2 and h+2 sharing one point, with all other lines pairs. Target k,h ≥ 1.",
    "why": "A flag can choose a nonshared point from each line before reaching their span. Its multiplicity contains a kh term invisible on both solved axes. That term can change the sign of the quadratic gamma discriminant.",
    "compute": "Write G=A+(k+h)B+khJ, with A=G_{q,m+3} and B=B_{q,m+1} from the log. The two selected points spend at least two of the five proper-flat ranks, so deg_m J ≤ 3. Recover J by 4.9 at k=h=1 and m=0,1,2,3. For m,k in {0,…,64} ∪ {2^s: 7≤s≤24}, k>0, write D=b²−4ac=αh²+βh+δ. This tests all h≥1: for α>0 check the integers bracketing −β/(2α), clamped to h≥1; for a negative tail double h until D<0; otherwise check h=1.",
    "progress_signal": "For a hit, report (q,m,k,h), independently recover H*=a(1+x)^5+bx(1+x)^3+cx²(1+x) by 4.1, and give the exact negative D. D=0 is not a hit. Alternatively, a nonnegative-coefficient expansion of D in m,k,h with positive constant excludes the entire family at that q."
  },
  {
    "id": "H2",
    "idea": "Vary only the hyperplanes above a fixed nonpaving lower lattice. Let D=M(K₄) ⊕ F₇ ⊕ U_{2,2}, with F₇ the Fano plane. Choose rank-6 or rank-7 D-flats pairwise meeting in D-rank at most 4. Make them hyperplanes of a rank-6 matroid, retaining every rank-5 D-flat not contained in a chosen block.",
    "why": "These are valid erections of Tr₅(D): the proposed hyperplanes are closed under rank-at-most-4 closure and every independent 5-set belongs to exactly one. Unlike in paving matroids, merging hyperplanes above Fano lines and above graphic triangles changes different lower flag counts. The corrections need not move a,b,c in the same proportions.",
    "compute": "For each of the 107 candidate blocks H, compute its single-block gamma correction Δ_H by 4.9. Every changed flag uses exactly one hyperplane, so G=G_empty+ΣΔ_H for any compatible selection. Test b²−4ac for all compatible selections of up to four blocks. To cover larger selections, maximize G_empty(t)+Σz_HΔ_H(t) at t=−1/4,−1/2,−1 by rational linear programming, with z_H≥0 and Σ_{H⊇Y}z_H≤1 for every rank-5 D-flat Y.",
    "progress_signal": "A compatible block list, its exact H*, and D<0 certify a counterexample; a fractional packing does not. Conversely, an LP upper bound strictly below zero at any one separator excludes every compatible selection, regardless of size."
  },
  {
    "id": "H3",
    "idea": "Test rank-11 binary lifts of the pentagonal prism and Petersen graph. Label their edges aᵢaᵢ₊₁, aᵢbᵢ, bᵢbᵢ₊ₛ modulo 5, with s=1 or 2. Give the two disjoint rim cycles the same nonzero two-bit gain, but require the full cycle space to realize two independent gains.",
    "why": "Each rim becomes independent in the lift, yet their ten-edge union is a circuit: the two gains cancel only when both rims are used. A cycle using spokes supplies the second gain. This creates a dependence across disjoint vertex sets without relaxing a circuit-hyperplane or lengthening a line, and tests a gamma polynomial of degree up to five.",
    "compute": "Append two binary rows to the graph incidence matrix, zero on the spanning tree of five spokes and four outer edges. On the six remaining columns enumerate row-reduced rank-two matrices whose outer column equals the nonzero sum of the five inner columns. There are 120 choices per graph before symmetry reduction. Compute binary ranks on the 2^15 edge subsets, extract flats, and obtain H* by 4.6–4.7. Sturm-test Q=H*/gcd(H*,(H*)').",
    "progress_signal": "Report s, the two six-bit rows, the exact H*, and Sturm variations with V(−∞)−V(+∞)<deg Q to certify a nonreal zero. Full real-root counts for all 240 labeled cases would exclude this mechanism on both hosts and strengthen the existing evidence favoring the conjecture, not prove it."
  }
]
