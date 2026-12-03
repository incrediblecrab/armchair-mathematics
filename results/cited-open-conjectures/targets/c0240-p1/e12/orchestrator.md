{
  "action": "synth",
  "reason": "The residual involution case reduces to the reported four- and six-point exclusions without enumerating overlap patterns. Any 1,025-hole witness would produce either 65 compatible holes for a six-point complement or 17 for a four-point complement.",
  "hypothesis": {
    "idea": "Prove the general bound M_G(D) ≤ M_Q(C)·M_Q(A), where M is the maximum compatible hole-family size, Q is the quotient by an involution, C is the set of occupied fibers of D, and A is the set of full fibers.",
    "why": "Map each hole H to its fiber-parity set P(H), the fibers it meets in exactly one point. If H∪K lies in D+t, then P(H)∪P(K) lies in C+π(t), so there are at most M_Q(C) parity sets. Within one parity class, encode H by recording membership of one fixed representative per fiber. This encoding is injective, and wherever two encodings differ, their holes together fill the fiber. Thus their symmetric difference lies in A+π(t).",
    "compute": "Down-compress each fixed-parity encoding family coordinate by coordinate. This preserves cardinality and the condition that each pairwise symmetric difference fits a translate of A: if compressed bits differ, the trace retaining bit 1 originally had both bits, so original representatives can be chosen with opposite bits; if compressed bits agree, the original difference can only be larger. In the resulting downset, X∖Y and Y are members, and their symmetric difference is X∪Y. The class therefore has size at most M_Q(A). For the residual profile, |C|=6 and |A|=4, giving 64·16=1,024 using the reported exclusions. This closes the ten-point case conditional on those exclusions, not the conjecture for arbitrary B."
  }
}
