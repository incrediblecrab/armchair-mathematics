{
  "action": "deepen",
  "reason": "Appending a singleton preserves real stability for every stable input Q. That isolates repeated-label insertion as the step to investigate, and there is an exact test of the stronger invariant that checks all directions, not just the observed rows.",
  "hypothesis": {
    "idea": "Appending a block of equal maximal labels preserves real stability of the normalized enumerator Q. Start with multiplicity 2, the first case not covered by the singleton argument.",
    "why": "Write D=∂X+∂Y+∂Z. The singleton updates for even and odd prefix size are respectively Q+2X·DQ and (Y+Z)Q+2YZ·DQ. After division by XQ or YZQ, these become 1/X+2DQ/Q and 1/Y+1/Z+2DQ/Q. Both have strictly negative imaginary part in the upper half-planes when Q is stable. If repeated blocks also preserve stability, coefficient extraction in X and specialization at Z=1 prove the conjecture.",
    "compute": "Derive both multiplicity-2 operators from [u²]F(A,B,C) and test stability on mixed prefixes before attempting a preservation proof. The unique star gives Q(0,1,0)=1, so Q(1,t,z) is monic in t. By homogeneity, hyperbolicity in the Y direction is equivalent to real-rootedness of this pencil for every real z; positivity puts the positive orthant in the same hyperbolicity cone. For each prefix, partition the real z-axis at the discriminant roots of the generic square-free part and use exact Sturm counts at one rational point per interval; endpoints follow by monicity and closure. If stability fails, retain the witness prefix and test its rows and short extensions. Only an exact deficient real-root count for a square-free row polynomial refutes the conjecture."
  }
}
