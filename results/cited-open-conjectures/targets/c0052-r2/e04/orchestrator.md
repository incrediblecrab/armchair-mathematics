{
  "action": "deepen",
  "reason": "The insertion recurrence rules out one suspected failure: the gamma coefficients of every row are nonnegative. A small positive H(0)/H(4) is therefore not evidence of an impending sign change. The untested risk is a pair of nonreal gamma roots in an interior row of a long, irregular profile.",
  "hypothesis": {
    "idea": "Search actual prefixes for interior rows whose gamma roots nearly coincide, then vary the order and size of the next repeated block to test for a collision.",
    "why": "Put S=y²+z², p=yz and a=uA. Then BC=((1+a²)p+aS)/(1−a²)² and B²+C²=((1+a²)S+4ap)/(1−a²)². Since A=x+uBC, insertion preserves nonnegative coefficients in x,S,p. After removing the parity factor, each row thus has the form P_i(t)=(1+t)^d G_i(t/(1+t)²) with G_i coefficientwise nonnegative. All nonzero real roots of G_i are negative and lift to real roots of P_i; a nonreal root of G_i is the failure to seek.",
    "compute": "Search ordered profiles of total size 40–120 mixing blocks of sizes 1–3 and 8–25. Scan all interior rows, ranking profiles within each gamma degree by the smallest adjacent gap in log(−root). Extend near-collision prefixes by several block sizes and test adjacent block swaps. Use numerical roots only for triage: certify any candidate by independently reconstructing P_i from the original A,B,C recurrence and reporting the ordered profile, i, exact coefficients, and a Sturm count for its square-free part strictly below its degree."
  }
}
