[
  {
    "idea": "Test PSU₆(2) on the 6,336 translates of a binary symplectic subgeometry, with stabilizer Sp₆(2).",
    "why": "The stabilizer misses only the prime 11 among the prime divisors of the group order. An element can preserve the projective subgeometry by cycling its three scalar lifts, a possibility that neither the line nor the frame tests in the log detect.",
    "compute": "Use a binary symplectic matrix as the Hermitian Gram matrix on F₄⁶. Set W=F₂⁶ and let ω generate F₄×. Orbit the unordered triple {W,ωW,ω²W} under SU₆(2), encoding each binary subspace by row reduction in F₂¹². The stabilizer of W is Sp₆(2), and the three scalars disappear in PSU. For each conjugacy class representative h of H=Sp₆(2), count the orbit triples f(h) fixed setwise. Compute δ=1−Σ_h 1/(|C_H(h)|f(h)).",
    "progress_signal": "Require 6,336 distinct triples and f(1)=6,336. The table of stabilizer class sizes and fixed-triple counts gives an exact fraction to compare with 89/325 without resolving any projective class splitting."
  },
  {
    "idea": "Test G₂(3) separately on its two orbits of nonsingular lines in the seven-dimensional trace-zero split octonions.",
    "why": "The split and unitary A₂ stabilizers capture different large tori: the split one contains elements of order 13, the unitary one elements of order 7. Over F₃ an element can also fix lines of both norm types through its ±1 eigenspaces. The logged proportions for Ω₇(3) do not determine the proportions in its proper subgroup G₂(3).",
    "compute": "Generate G₂(3) in its natural seven-dimensional representation and partition nonsingular lines by norm. For each orbit compute a point stabilizer H by Schreier generators and enumerate H; the two orders are only 12,096 and 11,232. For each h count the lines of the selected norm in ker(h−I) and ker(h+I), obtaining f(h). Compute δ=1−(Σ_h 1/f(h))/|H| separately for each orbit.",
    "progress_signal": "The orbit sizes must be 351 and 378, respectively. Return the fixed-line histogram for each stabilizer and its exact δ; taking the union of the two orbits would not certify a transitive example."
  },
  {
    "idea": "Test the three consecutive rank-three coset actions in the Suzuki tower: J₂/U₃(3), G₂(4)/J₂, and Suz/G₂(4).",
    "why": "At each inclusion the stabilizer misses just one prime divisor of the ambient order: 5, 13, and 11, respectively. Unlike a prime-order screen, the rank-three graph character can decide every mixed-order class without constructing a subgroup lattice.",
    "compute": "Use the permutation character of the Hall–Janko, G₂(4), or Suzuki graph, respectively. The nontrivial constituent degrees are (36,63), (65,350), and (780,1001). Identify the actual constituents from the graph action or its stabilizer fusion, not from degrees alone. Evaluate π=1+χ+ψ on the ordinary character table and sum the sizes of exactly the classes where π vanishes.",
    "progress_signal": "Check π(1)=100, 416, or 1,782 and report the zero-class labels, their total size D, and |G|. A strict integer inequality 325D<89|G| certifies a counterexample; if none passes, the three exact fractions exclude these actions."
  }
]
