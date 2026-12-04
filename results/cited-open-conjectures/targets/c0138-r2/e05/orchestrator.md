{
  "action": "deepen",
  "reason": "A Frey-curve catalogue gives an independent route around the unavailable abc catalogue. Its conductor cutoff limits the odd radical of a triple, not its height, so one scan can test triples above 10^12 in every degree and both defect signs.",
  "hypothesis": {
    "idea": "Search the triples encoded by curves with full rational 2-torsion in JohnCremona/ecdata, starting with the complete conductor range through 500,000.",
    "why": "For a primitive triple a+b=c, the curve y²=x(x−a)(x+b) has roots −b, 0, a. Their adjacent gaps recover b and a, and a change to a minimal Weierstrass model scales both gaps equally. The odd part of the conductor is exactly the odd part of rad(abc).",
    "compute": "Process every curve, not just one representative per isogeny class. Sort the three rational 2-torsion x-coordinates, clear denominators in their adjacent gaps, divide by the gcd, and order the resulting triple. Deduplicate and retain b² > rad(abc)³. For each orientation (T,U) of (b,c), test every s ≥ 4 dividing the gcd of the prime exponents of T. Set p=T^(1/s), take the largest q with q^s dividing U, and set k=U/q^s; this q minimizes P=a p U/q^(s−1). Check eligibility and b² > P³ exactly. Use 2+109·9^5=23^5 as a pipeline control: it must pass the radical filter but fail at P=45,126. Report catalogue coverage separately from any global conclusion."
  }
}
