{
  "action": "swarm",
  "reason": "Start in rank 4 with matroids not realizable in characteristic zero, where classical Kawamata–Viehweg vanishing does not settle the sign. In parallel, check which low-rank cases the paper already proves.",
  "hypothesis": {
    "idea": "Test the dual Fano matroid, the Vámos matroid, and PG(3,2) for integral nef divisors just inside the big cone.",
    "why": "Small positive top self-intersection leaves room for lower-degree terms to reverse the sign of the inverse Euler characteristic. Symmetry reduces the first search, but a negative result for symmetric divisors does not rule out asymmetric ones.",
    "compute": "Derive the exact inverse Euler polynomial from the paper’s K-ring formulas for each matroid. Test small integral divisors, starting with orbit-constant coefficients. For any negative signed value, certify nefness for every flag orbit under the divisor’s stabilizer, including the empty flag, by giving rational shifts c_G = a_G + sum_{i in G} lambda_i with sum_i lambda_i = 0. Compute the top self-intersection separately in the Chow ring and retain the candidate only if it is positive."
  }
}
