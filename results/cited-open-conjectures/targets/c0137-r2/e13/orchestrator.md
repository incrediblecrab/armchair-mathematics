{
  "action": "deepen",
  "reason": "At most 7,776 interpolation tuples cover an unbounded class of unequal-totient pairs. A single exact unit-octic divisor there would disprove the conjecture: after cyclotomic stripping, the monic residual has constant term of absolute value 2, so the cofactor cannot be constant.",
  "hypothesis": {
    "idea": "Search for a monic nonreciprocal octic factor F with F(0)=1 by reconstructing it from values at roots of unity of orders 1, 2, 3, 4 and 6.",
    "why": "First take pairs for which both cyclotomics have unit values at all five orders and their sum S vanishes at none. Then S(±1)=2. Since F has no real roots, F(1) and F(−1) are positive divisors of 2; parity forces them to agree. At i, ζ₃ and ζ₆, F divides a nonzero sum of two units in the Gaussian or Eisenstein integers, so 0<|F|≤2. These rings give respectively 12, 18 and 18 possible values. The five cyclotomic moduli have total degree eight, so each of the 2·12·18² tuples determines at most one monic octic.",
    "compute": "Enumerate the tuples by rational polynomial CRT. Retain integral, irreducible, nonreciprocal octics with constant 1 and no real roots. For each survivor run the factor-first opposite-remainder search, deriving its octic resultant bounds rather than reusing sextic cutoffs. For a hit, output the indices and exact factorization after dividing by gcd(S,x^|φ(n)−φ(m)|−1). If the first class yields none, extend to pairs with exactly one exceptional node: enumerate divisors of S(ζ) there, or of S′(ζ) if S(ζ)=0, since torsion zeros are simple. Report the two classes separately."
  }
}
