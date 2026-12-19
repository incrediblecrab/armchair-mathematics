[
  {
    "idea": "Test F4(2) on the 69,888 cosets of its B4(2) subgroup H ≅ Sp8(2).",
    "why": "The analogous Weyl-group action factors through S3 on three points, with derangement proportion 1/3. At q=2 this is not a lower bound: elements outside the regular semisimple classes can change the proportion. H also contains every prime divisor of |F4(2)| except 13.",
    "compute": "In GAP CTblLib, take the ordinary tables `S8(2)` and `F4(2)` and their stored subgroup class fusion f. Let I be the target class positions outside the image of f. Compute d = sum(1/c_i for i in I), where c_i is the target centralizer order. If only possible fusions are available, accept d only if every possible fusion gives the same value.",
    "progress_signal": "The omitted class positions, their centralizer orders and the sign of 325d−89 decide this action exactly. Missing orders alone do not."
  },
  {
    "idea": "Test Sp(2m,2), for m = 3, 4, 5, 6, on each of its two orbits of quadratic forms polarizing to the natural symplectic form B.",
    "why": "Every element preserves at least one quadratic refinement, and some preserve refinements of both signs. A counterexample needs just one sign to be preserved by more than 236/325 of the group. These are actions on forms, not on totally singular subspaces.",
    "compute": "Choose a plus-type form Q0. All refinements are Q_a(v)=Q0(v)+B(a,v), with sign indexed by Q0(a). For each symplectic matrix class representative g, solve Q_a(g e_i)=Q_a(e_i) on a basis; these equations are linear in a and sufficient because the polar forms agree. Record which values of Q0(a) occur among the solutions and weight that record by the class size.",
    "progress_signal": "The class-size total preserving minus only is the exact derangement count on plus forms, and conversely. Compare each count D by 325D < 89|Sp(2m,2)|; the total preserving neither sign must be zero."
  },
  {
    "idea": "Test PSU(n,q) on nondegenerate Hermitian lines, first at (n,q) = (6,2), (9,2), (4,3) and (6,3).",
    "why": "Unlike the PSL projective-point action, an eigenline can be singular and therefore not a point of this action. These parameters also have gcd(n,q+1)>1, so multiplying by scalars cannot move uniformly between all determinant cosets; a GU proportion is not a substitute for the SU proportion.",
    "compute": "Enumerate matrix conjugacy classes in GU(n,q), retaining entire classes of determinant one. For each representative g and each λ with λ^(q+1)=1, restrict the Hermitian form to ker(g−λI). A fixed nondegenerate line exists exactly when at least one restriction has nonzero Gram matrix. Sum the sizes D of retained classes for which every restriction is zero.",
    "progress_signal": "The retained sizes must sum to |SU(n,q)|. Scalar matrices fix every line, so D/|SU(n,q)| is exactly the PSU derangement proportion, even if a GU class splits in SU. A negative integer 325D−89|SU(n,q)| certifies the indicated parameter."
  }
]
