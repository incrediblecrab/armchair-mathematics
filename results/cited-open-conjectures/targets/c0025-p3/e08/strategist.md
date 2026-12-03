[
  {
    "idea": "Test PSU₄(3) on the 162 cosets of PSL₃(4).",
    "why": "The stabilizer meets every class of orders 5 and 7: the Sylow subgroups for both primes have prime order, so meeting one subgroup covers all its generators. These classes already cover 1/5 + 2/7 = 17/35 of the group. A violation needs more than 547/2275 additional coverage.",
    "compute": "Use the standard 275-point McLaughlin action. Stabilize one point, take its orbit of length 162, and restrict the point stabilizer G = PSU₄(3) to that orbit. For each G-class representative, count fixed points on those 162 points and sum the sizes of the zero-fixed-point classes. This needs no inferred class fusion.",
    "progress_signal": "Recover the 17/35 contribution as a check, then report the missed class sizes and the sign of 325D − 89·3265920."
  },
  {
    "idea": "Test G₂(4) on split and nonsplit quadratic étale subalgebras of the split octonion algebra, as two separate actions of degrees 2080 and 2016.",
    "why": "An automorphism can fix a quadratic subalgebra setwise while exchanging its two generators. The split stabilizer SL₃(4):2 contains elements of order 21, and the nonsplit stabilizer SU₃(4):2 contains elements of order 13. Neither action inherits the missing-order certificate for G₂(4)/J₂.",
    "compute": "Choose ω in F₄ with ω²+ω+1=0. Enumerate the 4⁸ octonions once. For n=0 and n=ω separately, retain x of trace 1 and norm n, pairing x with x+1. Each pair represents exactly one subalgebra of the selected type. For each ambient class representative g, count the pairs with gx=x or gx=x+1, then sum the class sizes for which the count is zero.",
    "progress_signal": "The pair counts must be 2080 for n=0 and 2016 for n=ω. Each class-size-weighted mean fixed-pair count must be 1. Compare each zero count separately with 89|G₂(4)|/325; pooling the orbits would not test a transitive action."
  },
  {
    "idea": "Test the rank-three sporadic actions Ru/²F₄(2) and Suz/G₂(4), of degrees 4060 and 1782.",
    "why": "Here the Lie groups are stabilizers, not ambient groups. In particular, Ru has the full ²F₄(2) as stabilizer, so the equality found inside its simple derived subgroup does not determine this action. Both degrees are small enough to certify the result directly from permutations.",
    "compute": "Use the standard ATLAS permutation representations of the simple groups Ru and Suz in those degrees. For one representative of each conjugacy class, record its class size and number f of fixed letters. Sum the sizes with f=0; this avoids both coset construction and ambiguity about subgroup embeddings.",
    "progress_signal": "For each action the weighted sums of f and f² must be |G| and 3|G|, respectively, by transitivity and rank three. The zero row of the same histogram gives the exact D for the strict test 325D < 89|G|."
  }
]
