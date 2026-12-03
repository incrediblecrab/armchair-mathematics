{
  "action": "deepen",
  "reason": "The fiber argument may rule out every finite latin quandle with solvable inner group, without a table census or a coefficient bound. More sharply, it would force the inner group of a smallest counterexample to have no nontrivial solvable normal subgroup.",
  "hypothesis": {
    "idea": "For any nontrivial elementary abelian normal subgroup N of Inn(X), projection to the orbit quandle X/N sends every nonzero integral idempotent to a nonzero idempotent of the same augmentation.",
    "why": "Write N additively and let C_b be conjugation by S_b on N. Then (n·a)*(m·b) = (C_b(n) + (1−C_b)(m))·(a*b). This gives the two fiber maps needed for the augmentation-ideal argument even when N has different stabilizers on different orbits.",
    "compute": "For N of exponent p, set M=F_p[X] and let I be the augmentation ideal of F_p[N]. Prove ker(M→F_p[X/N])=IM and, using the displayed identity on orbit representatives, (I^r M)(I^s M)⊆I^(r+s)M. Since I is nilpotent, repeated squaring kills any idempotent in the kernel; lift the exclusion to Z by repeated p-divisibility. Verify that X/N is latin by surjectivity of its finite rows. Then descend in quandle size: any nontrivial solvable normal subgroup of Inn(X) contains an elementary abelian subgroup normal in Inn(X), so a smallest counterexample must survive the stated filter."
  }
}
