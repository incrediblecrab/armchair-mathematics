{
  "action": "deepen",
  "reason": "At n=33, full cyclic invariance leaves gaps in the available code dimensions. Invariance under the order-three subgroup allows every dimension and reduces the 33 translate restrictions to 11 representatives. A fiber bound first removes two classes of patterns without any code search.",
  "hypothesis": {
    "idea": "For n=33, only patterns with both a singleton and a doubleton among the eleven order-three fibers need searching. On those mixed patterns, test whether an order-three-invariant code certifies the star bound.",
    "why": "Let a_j count fibers containing j points of B. Project family indicators modulo the repetition space {000,111} in each fiber. The two quotient bits agree on a translate of the full fibers; within a projection class, the repetition bits agree on a translate of all occupied fibers. Applying the known order-11 agreement bound one bit at a time gives 2^(33-b+a_2). Projecting onto parity instead gives 2^(33-b+a_1): parity agrees on full fibers, and within a parity class agreement on two coordinates forces the entire triple to agree. The better bound is exactly the star when min(a_1,a_2)=0.",
    "compute": "Enumerate mixed affine classes by b, prioritizing b=4 through 9. Split each triple into its repetition bit and its even-parity plane, identified with F4. Test codes U⊕W with U binary-linear in F2^11, W F4-linear in F4^11, and dim(U)+2 dim(W)=b+s for s=0,1,2. Compute restriction kernels for 11 shifts, restore all three rotations to form D, and test the exact no-2^s-clique criterion. Record generators for successful certificates. Send unresolved classes to exact weighted-mask search; only an explicit compatible family of more than 2^(33-b) members counts as a counterexample."
  }
}
