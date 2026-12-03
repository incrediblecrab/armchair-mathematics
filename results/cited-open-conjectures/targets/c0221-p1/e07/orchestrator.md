{
  "action": "deepen",
  "reason": "Test the mixed \(S_3\) symmetry of three marked rows. A pair of marks can occupy the same column in this sector, unlike in the alternating sector, but a triple collision vanishes. This isolates pair collisions in the presence of a third mark, a case not covered by the degree-two result.",
  "hypothesis": {
    "idea": "Look for a rank jump in the standard \(S_3\) component of multidegree \((d,1,1,1)\) for \(n=5\). Start with \((m,r)=(2,(0,0,1,1,1))\) and \((11,(0,1,2,4,7))\), with \(d=\\sum_j r_j+mB-3\) and \(B=3,4,\\ldots,13\).",
    "why": "The first profile tests repeated zero-capacity boundaries; the second retains a zero boundary while giving all five columns distinct deformation weights. Starting at \(B=3\) allows a third deletion order, which must not be omitted from the classical comparison.",
    "compute": "In divided powers index columns by \((b,f)\), where \(|b|=B\) and \(f:[3]\\to[5]\) assigns marks with occupancy at most \(r_j+mb_j\) in column \(j\). For each \(1\\le k\\le B\) and deleted mark set \(S\) with \(|S|\\le mk\), residual row \((a,g)\) sums columns \((a+ke_j,g\\cup\\{S\\to j\\})\) with weight \(1+q(r_j+ma_j)\). Apply the standard projector \((2e-(123)-(132))/3\), permuting deleted labels in the target as well. Compute the exact classical rank \(R\) of the full projected stack, skipping full-column-rank blocks. Screen the others at integer \(q\) modulo primes greater than 3. For any increase, return the block, \(R\), and a reproducibly indexed \((R+1)\)-minor with nonzero modular determinant; matching screens alone are inconclusive."
  }
}
