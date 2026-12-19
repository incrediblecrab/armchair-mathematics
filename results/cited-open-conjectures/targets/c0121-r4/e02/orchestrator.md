{
  "action": "deepen",
  "reason": "Search for a coordinate gap on an exposed Newton face. Unlike increasing a degree cutoff, this can detect a failure requiring arbitrarily many compatible factors and recover their multiplicities from an integer relation.",
  "hypothesis": {
    "idea": "For some initial seed, compatible cluster variables, and direction j, the exponent differences on a common exposed face generate a lattice L with L ∩ Z e_j = d Z e_j for d > 1.",
    "why": "Choose the exposing weight w with w_j = 0. If two product terms on the maximizing face differ by d e_j, every intermediate exponent has the same weight, so no term below the face can fill the gap. A shortest lattice relation realizes both endpoints in one cluster monomial: for each summand u−v, use one copy of the variable supplying u and v. The gap disproves unimodality; d = 2 also disproves log-concavity.",
    "compute": "Start with the branched A8 seed in the 11-gon with diagonals (02,24,46,68,08,(8,10),04,06). Test its one-vertex rotation as the factor cluster, then other triangulations. Compute exact Ptolemy supports. For each j, test integer weights with w_j = 0, prioritizing ties on several factors. Form the matrix of within-factor differences of maximizing exponents; use Smith normal form to find d and recover a relation, prioritizing d = 2. For any hit, report the factors and multiplicities, fixed exponents, and exact endpoint and intervening coefficients from face multiplication. A negative search rules out only the faces tested."
  }
}
