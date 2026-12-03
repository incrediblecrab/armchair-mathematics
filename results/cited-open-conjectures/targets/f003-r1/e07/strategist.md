[
  {
    "idea": "Test the determinant-split graph–field classes of PSL₃(4): take c=Aθ, where B*=transpose(B² entrywise), θ(B)=(B*)⁻¹, and det(A) is either nonidentity element of F₄×.",
    "why": "The inverse obstruction from the graph-only search fails here for a specific reason. The inverse of Aθ is A*θ, but det(A*)=det(A)²≠det(A). Projective rescaling cannot change the determinant since every nonzero scalar has cube 1. Thus c⁻¹ cannot be a PSL₃(4)-conjugate of c.",
    "compute": "Partition the 40,320 projective matrices of these two determinants into orbits under A↦tAt*, t∈SL₃(4). For each representative A, hash the full row B↦[B(A*)⁻¹B*] over its orbit. Transitivity makes one injective row sufficient for latinity. On survivors, test coefficients in {−2,−1,0,1,2} on the six shortest stabilizer orbits of size at most 32, zero elsewhere, using precomputed orbit-sum products.",
    "progress_signal": "Return either two distinct columns with the same image for each rejected class, or a full-size row image for a surviving class. A coefficient hit counts only after expanding the full table and checking nonzeroness, zero sum, and every integer coefficient of u²−u."
  },
  {
    "idea": "Search from a four-point block rather than from an automorphism class: a simple inner group G could act imprimitively on the witness, with tetrahedral subquandles as blocks and a primitive action on the block set.",
    "why": "A right translation at a point of a block fixes that point, so it preserves the block. The block therefore inherits latinity. The unique four-point latin quandle has Inn=Aut=A₄, forcing the block stabilizer M to induce exactly A₄ on it. This gives a small-index subgroup test without assuming the blocks define a quandle quotient.",
    "compute": "Use primitive-group catalogue actions of nonabelian simple G with degree d≤128 and |G|≤2,000,000, skipping excluded socles. In a point stabilizer M, enumerate index-four subgroups H whose coset action has image A₄. Test composite-order c∈Z(H) inducing a 3-cycle on the block and satisfying C_G(c)=H. Construct cᴳ and check its conjugation row; its table has order only 4d≤512. On latin survivors, test one +1 and one −1 in each of three blocks, taking block triples up to G.",
    "progress_signal": "An empty subgroup or centralizer list excludes this block mechanism for that catalogue action, regardless of coefficients. A surviving latin table is a host, not a counterexample; retain a signed vector only if its square agrees at off-support points as well."
  },
  {
    "idea": "Test whether four support points suffice with unequal integer weights, without imposing any bound on their magnitudes.",
    "why": "The signed four-point exclusion does not settle this. For a fixed supported output z, its diagonal contribution is a_z². All other contributing cells form a partial matching among the six off-diagonal cells on the other three points. There are just 18 such matchings, independent of the weights or ambient order.",
    "compute": "Enumerate at most 18⁴ matching tuples, discarding reused cells. For a=(p,q,−r,−s), p+q=r+s, sieve the four coefficient equations modulo 2,3,5,7,11. Require a nonzero residue vector, not four nonzero entries: an integral idempotent is primitive because gcd(a)² divides every coefficient of a²=a. For surviving tuples substitute q/p and r/p, eliminate the scale using the first equation, and solve the resulting cubics over Q. For integral solutions, test whether the unused cells partition into zero-weight matchings for outside outputs.",
    "progress_signal": "A modular contradiction excludes a matching tuple at every coefficient height. An integral weight vector with compatible outside cancellations gives a concrete partial table for a distributivity and finite-completion search. Unresolved algebraic families remain open; a partial table alone is not a witness."
  }
]
