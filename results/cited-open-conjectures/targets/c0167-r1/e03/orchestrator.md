{
  "action": "synth",
  "reason": "The minimum-degree filter misses graphs even one degree below its cutoff. Combining the Randić defect identity with a centered adjacency bound gives a stronger screen that depends only on the degree sequence, so it can exclude whole classes before another family search.",
  "hypothesis": {
    "idea": "A violation requires degree irregularity large enough to pass two competing tests: it must lower R without lowering the upper bound on λ₂+1 even more.",
    "why": "Let b be the mean degree, v the degree variance, P=I−J/n, and S=2(A+I)−J. For θ=λ₂+1>0, interlacing gives 4θ²≤‖PSP‖_F²=n²−(2b+2−n)²−8v. Meanwhile, subtracting 1/√b from both endpoint terms in the Randić defect identity gives n−2R≤2nv/[b(√δ+√b)²]. Since n−2θ≥4v/n, these bounds already exclude every graph with b(√δ+√b)²≥n²/2, including cases with δ well below n/2−1.",
    "compute": "Screen unequal clique cores with independently deleted internal stars and partially shared connector vertices. Discard a tuple if 4R²≥n²−(2b+2−n)²−8v or if m≥λ₁θ. For survivors, compute the symmetric quotient on twin classes. Certify a violation only with explicit parameters and a rational q>R for which the quotient of A+I−qI has at least two positive eigenvalues by exact inertia."
  }
}
