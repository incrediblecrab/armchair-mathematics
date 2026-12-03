{
  "action": "deepen",
  "reason": "The radical-free reduction leaves groups with arbitrarily many simple factors. A cycle of factors gives a smaller, necessary latinity test that does not require enumerating those groups or searching idempotent coefficients.",
  "hypothesis": {
    "idea": "Every nontrivial action of a class representative on a cycle of nonabelian simple factors admits a local row collision. Test this first for cycles of length at least two; even a proof for those cycles alone would narrow the search to actions that preserve each factor.",
    "why": "Take a minimal normal subgroup T^k and one cycle of c on its factors, with product B=T^m. The class c^B is a finite subquandle, so it must be latin. Its image under restriction to Aut(B) must also be latin. After identifying the factors, this image is the B-conjugacy class of a cyclic shift σ twisted at one position by α∈Aut(T). Thus a collision in this model rules out the original class, regardless of the other cycles.",
    "compute": "Prove and exploit this certificate: choose 1≠h∈Fix_T(α) and put d=(h,…,h), which centralizes σ. Seek s∈σ^B with sd∈σ^B; then s and sd give the same row output at σ. Writing s=bσb⁻¹ reduces the membership test to whether σ(b⁻¹db) is B-conjugate to σ. Derive the exact cyclic product test. In particular, a product of m independently chosen T-conjugates of h equal to 1 should suffice. This would exclude every even m when α fixes an involution, and every odd m≥3 when it fixes an involution whose T-class contains all three involutions of a Klein four group. Check the derivation and explicit collisions first on A₅, then test twisted cycles where neither shortcut applies. Treat a surviving cycle only as a necessary condition, not as a counterexample."
  }
}
