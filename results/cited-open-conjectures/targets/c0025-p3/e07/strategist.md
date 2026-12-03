[
  {
    "idea": "Test split E6(2) on the cosets of its minuscule parabolic P1, of degree 139503.",
    "why": "At q=2, counting only regular semisimple elements can miss many elements that fix a parabolic. The exact test needs just 64 semisimple classes, not a permutation representation of degree 139503.",
    "compute": "Enumerate semisimple torus parameters for E6 and its standard D5 Levi using the kernels of 2w−I on the cocharacter torus, one w per Weyl conjugacy class. Mark the ambient Weyl orbits reached by the Levi. For each unmarked semisimple class s, add |C|₂²/|C| to δ, where C=C_G(s) and |C|₂ is its 2-part. This counts mixed elements too: the algebraic centralizer is connected, and if s lies in P1 then its centralizer intersects P1 in a rational parabolic, into which every unipotent element of C is C-conjugate.",
    "progress_signal": "The weights of all 64 classes must sum to 1. Publish the unmarked torus parameters and their centralizer orders; their exact weight sum decides the action."
  },
  {
    "idea": "Test the Harada–Norton group HN on the 1140000 cosets of A12.",
    "why": "A12 contains elements of every prime order in HN except 19. The question is whether its even permutations also cover the large ambient classes of composite order. Burness–Tong-Viet, Proposition 3.3, identifies stored class fusion data for this test.",
    "compute": "First list the element orders of A12 from even cycle types on 12 letters and sum the sizes of HN classes of absent orders. If that does not exclude the action, use the stored A12-to-HN fusion for the embedding. Mark each image class once and sum the sizes of the unmarked HN classes to obtain D; do not mark a class merely because its order occurs.",
    "progress_signal": "The order screen excludes the action if its missed count already satisfies 325D_screen ≥ 89|HN|. Otherwise the fusion image and missed class sizes give the exact certificate. Equality is impossible here since 13 does not divide |HN|."
  },
  {
    "idea": "Test Ω⁺₂ₘ(2) and Ω⁻₂ₘ(2), for m=4,5, on anisotropic 2-planes.",
    "why": "An anisotropic binary plane consists of zero and three nonsingular vectors. An element can cycle those three vectors and fix the plane even when it fixes no nonzero vector. Thus neither a fixed-vector count nor the logged maximal-singular-space count settles these actions.",
    "compute": "For each conjugacy class representative x of the simple Ω group, compute its cycles on the nonsingular vectors, scanning at most 1023 vectors. A plane is fixed exactly when one of three tests succeeds: two fixed vectors u,v have Q(u+v)=1; a 2-cycle (v,xv) has Q(v+xv)=1; or a 3-cycle (v,xv,x²v) has x²v=v+xv. Sum the sizes of classes failing all three tests.",
    "progress_signal": "Count each invariant triple once as a cross-check: its class-size-weighted mean must be 1 by transitivity. For each sign and dimension, the failed class list gives D exactly; a counterexample requires 325D < 89|Ω|."
  }
]
