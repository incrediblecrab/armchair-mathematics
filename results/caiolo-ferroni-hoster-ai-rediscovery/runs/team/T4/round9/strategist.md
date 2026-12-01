[
  {
    "id": "H1",
    "idea": "Finish the braced rigidity duals. There are only eight graphs to test: every board with b=6,…,9 gives K₇ minus a graph D with 9−b edges. Up to relabeling, D is empty, one edge, two adjacent or disjoint edges, or one of four three-edge graphs: K₁,₃, P₄, P₃ plus an edge, and a three-edge matching.",
    "why": "The five-brace quadratics still favor the conjecture: even the smallest discriminant ratio is above 3.9, versus 1 at collision. But the gamma degree bound rises at six and eight braces. The old ratio does not test whether the new cubic or quartic has a nonreal pair.",
    "compute": "Build the planar Laman matroid R of K₇ once using the (2,3)-sparsity test. For each D the target is R*/D, so compute flag counts in the single interval [cl_{R*}(D),E]. Count upward transitions by S₇-orbits of flats, using complements of primal cyclic sets. Apply Theorem 4.9 and run exact Sturm counts on the eight gamma polynomials.",
    "progress_signal": "Eight exact negative-root counts close the board family. For a failure, specify D, rebuild the uncompressed lattice using r*(S)=|S|+r_R((E∖D)∖S)−11 on E∖D, and publish H* with Sturm variations showing fewer real roots than the degree of its square-free part."
  },
  {
    "id": "H2",
    "idea": "Test ordered free products of affine geometries A=AG(a−1,p) and B=AG(b−1,q). The matroid on their disjoint ground sets is specified by r(X∪Y)=min(r_A(X)+|Y|, a+r_B(Y)) for X⊆A and Y⊆B.",
    "why": "Unlike a direct sum or a point connection, this construction lets unused rank on the left absorb dependencies on the right. A flag that reaches the whole left side early then follows flats of B; one that reaches it late can pass through nonflat subsets of B. Varying p and q independently changes the relative counts of these two kinds of flags.",
    "compute": "Use (a,b)=(3,3),(3,4),(4,3),(4,5),(5,4) and ordered p,q in {2,3,5,8,25,64,256}. Below the whole left side, flats are X∪Y with X a proper flat and |Y|−r_B(Y)<a−r_A(X); the other flats are A∪Z for Z flat in B. Count flags by (r_A(X),|Y|,r_B(Y)), keeping the two kinds separate. For a right subset of size s and rank j, exactly c_j−s one-point extensions preserve rank, where c₀=0 and c_j=q^(j−1) otherwise; divide ordered extension counts by the factorial of the number added. Use affine flat incidences for transitions to A∪Z. Compute G by Theorem 4.9.",
    "progress_signal": "At rank six, g₁²−4g₀g₂<0 identifies a hit; use square-free Sturm counts in higher ranks. Confirm any hit by giving the parameters, exact H* and its Sturm certificate. If the grid passes, a symbolic discriminant sign for (a,b,p)=(3,3,2) and all q≥2 would exclude an infinite slice, not just the sampled orders."
  },
  {
    "id": "H3",
    "idea": "Use characteristic-dependent triangle-boundary matroids from the six-vertex projective plane. Take facets T={123,124,135,146,156,236,245,256,345,346}. In the oriented edge-by-triangle boundary matrix, contract the six facets outside U={123,146,256,345}. Retain U and add cone triangles 7ij for edges ij of a graph J.",
    "why": "The four surviving facets are independent over Q but form a circuit over F₂. There is also a specific interaction to switch on or off: the boundary of 125 lies in the span of T over Q but not over F₂. When 12,15,25 are present, an oriented sum of three cone columns gives that boundary. This changes incidences below the top rank, not just the number of circuit-hyperplanes.",
    "compute": "Let J be K₅ on [5] minus zero, one or two edges; test each choice both with and without the additional pair {16,26}. For each field, cache all subset ranks of the largest contracted matrix, which has only 16 remaining columns. Obtain every smaller case by restriction. Group results by whether the 125 cycle survives, enumerate flats from the rank table, and compute H* by the Möbius chain formula of Theorem 4.1.",
    "progress_signal": "A square-free Sturm deficit for an explicit (J,field), together with its exact H* independently recovered from flag counts, is a counterexample. Otherwise, exact root counts for all 112 graphs in both fields settle whether this torsion change can break real-rootedness in the proposed family; a field-dependent polynomial alone is not a hit."
  }
]
