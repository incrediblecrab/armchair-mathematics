[
  {
    "id": "H1",
    "idea": "Test rank-six Veronese matroids in which smooth and reducible conics share four points. They give hyperplanes of the same rank but with different flats beneath them.",
    "why": "Over F₅, the six Veronese points of a smooth conic form U_{5,6}: any five are independent. A reducible conic instead contains two six-point rank-three flats. Removing a shared point changes both kinds of hyperplane at once. The test is whether this raises the quadratic gamma coefficient enough to overcome the linear one.",
    "compute": "In PG(2,5) use the pencil spanned by X(Y−Z) and Y(X−Z), with base set B={(1,0,0),(0,1,0),(0,0,1),(1,1,1)}. Fix R: X(Y−Z)=0. Retain R minus B, any subset of B, and the non-base points of any nonempty selection of the three smooth members. These are 112 masks on at most 17 points. Use columns (X²,Y²,Z²,XY,XZ,YZ). Intersect the master matroid's flats with each mask, deduplicate, and compute G=a+bt+ct² from flag counts by Theorem 4.9.",
    "progress_signal": "A mask with b²−4ac<0 gives an exact certificate; report the mask and H*=(1+x)⁵G(x/(1+x)²), independently checked by Propositions 4.6–4.7. Otherwise the exact minimum of b²/(4ac) and its attaining mask quantify how close this family comes. The evidence so far favors the conjecture."
  },
  {
    "id": "H2",
    "idea": "Test generic planar rigidity matroids of two rigid pieces joined at a hinge, varying the placement rather than just the number of braces.",
    "why": "Two K₄s sharing one vertex have rank ten; any cross brace fixes the hinge and raises the rank to eleven. Further braces cannot change the total rank, but can change which partially built subgraphs are rigid. Four braces forming a four-vertex path plus a separate edge, versus two disjoint three-vertex paths, give a control with identical brace degrees on both sides.",
    "compute": "Take cliques on {0,1,2,3} and {0,4,5,6}. Enumerate the 3×3 cross-brace masks of weights 3, 4 and 5 modulo row permutations, column permutations and transpose. Each graph has at most 17 edges. Compute subset ranks exactly using Laman independence: every vertex subset W of size at least two must induce at most 2|W|−3 edges in an independent set. Extract flats, compute H* by Propositions 4.6–4.7, and use rational Sturm counts on its square-free part.",
    "progress_signal": "Fewer negative roots than the square-free degree certifies a nonreal pair, since gamma-nonnegativity excludes positive roots and H*(0)>0. Report the brace mask, integer H*, and Sturm variations at −∞ and 0. If every mask passes, this excludes the entire brace family; comparing the two degree-matched masks isolates the effect of brace placement."
  },
  {
    "id": "H3",
    "idea": "Construct rank-seven matroids by two successive nonprincipal modular-cut extensions, with the second point constrained by sets that cross the blocks used for the first.",
    "why": "The first point makes three originally disjoint rank-four flats meet. The second can lie in one of those enlarged flats and also in flats assembled from the other two blocks. A flag can therefore encounter both changes. Modular cuts ensure the result is a matroid without requiring the prescribed incidences to have a field representation.",
    "compute": "Partition U_{7,12} into four-sets A,B,C. Extend by p using the upward closure of {A,B,C}; this is a modular cut because any two distinct blocks have union of size eight. For the second extension, seed a cut with A∪{p} and one or two subsets of B∪C of sizes four or five, each taking one to three points from each block. For two seeds require their union to be B∪C. Reduce by block symmetries, close upward and under intersections of modular pairs, and discard principal cuts and cuts containing a flat of rank at most one. For each surviving cut K, use r(X∪{e})=r(X)+1[cl(X)∉K]. Enumerate flats on the resulting 14 elements and compute the cubic G by Theorem 4.9.",
    "progress_signal": "A negative cubic discriminant certifies a nonreal pair. Record the generating sets for the cut, the exact discriminant, and H* reconstructed by flat recursion. If all discriminants are positive, the finite family is excluded; comparing each two-seed case with its one-seed controls tests whether the added incidence moves roots toward collision."
  }
]
