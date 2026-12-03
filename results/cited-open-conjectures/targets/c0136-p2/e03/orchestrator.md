{
  "action": "deepen",
  "reason": "At (g,p)=(55,11), a counterexample with the fewest marks can only have 12, 23, or 34 marks. The Liu–Xu n-point recursion has divisor (109+n)S, where S is the sum of the variables. By minimality and the lower-genus bounds, multiplying its numerator by 11^11 clears all 11-denominators. Since S is primitive, an excess requires n ≡ 1 mod 11. The DVV reduction gives n ≤ 40, and the one-point formula excludes n=1.",
  "hypothesis": {
    "idea": "Test 12 marks first: it is the smallest possible witness size and the only candidate for which 109+n is divisible by 11².",
    "why": "Writing N=121 S F_{55,12}, the known upper bound makes 11^11 N divisible coefficientwise by 11. An exponent-12 integral exists at this arity exactly when 11^11 N is not zero modulo 121. This gives a test using only lower-genus or fewer-mark inputs, without imposing the symmetry of the earlier eleven-equal-variable test.",
    "compute": "Evaluate 11^11 N modulo 121 at distinct points in an unramified 11-adic extension, retaining enough precision for internal divisions and choosing unit subset sums. If a value is nonzero, isolate a nonzero monomial coefficient by interpolation, then check the at most twelve adjacent coefficients of F contributing to it through S. Report the explicit admissible profile and its exact nonzero residue 11^12 I mod 11. Zero sampled values are not an exclusion."
  }
}
