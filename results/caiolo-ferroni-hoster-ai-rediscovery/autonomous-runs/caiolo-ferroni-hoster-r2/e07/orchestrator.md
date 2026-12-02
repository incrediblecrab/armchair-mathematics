{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. A higher-rank overlap gives a test that direct sums and marked 2-sums miss: deleting the shared points removes flats inside the overlap while preserving flats that span it from outside. Both effects can be computed exactly without enumerating points.",
  "hypothesis": {
    "idea": "Over F_q take V = W ⊕ X₁ ⊕ ⋯ ⊕ Xₖ and fix W₀ ≤ W. Represent a matroid by all projective points in each W ⊕ Xᵢ outside W, together with the points of W₀. Test unequal branch dimensions and vary dim W₀ from 0 to dim W, comparing partial deletion with both endpoints.",
    "why": "Even when W₀ = 0, any branch containing an outside point can span part or all of W using outside points alone. Thus partial deletion changes flags confined to the core without removing the corresponding higher flats. Unequal branches let these flag contributions enter at different ranks.",
    "compute": "Index a flat with span S by c = dim(S ∩ W), h = dim(S ∩ W₀), and uᵢ = dim(S ∩ (W ⊕ Xᵢ)) − c. Its rank is c + Σuᵢ; a pure-core type (all uᵢ = 0) is allowed only if h = c. For an admissible lower type (c′,h′,u′), its multiplicity inside a fixed upper flat is [h choose h′]_q [c−h choose c′−h′]_q q^((h−h′)(c′−h′)+(c−c′)Σu′ᵢ) ∏ᵢ[uᵢ choose u′ᵢ]_q, by choosing the lower core and then the branch subspaces lifting their projections. Check this count against direct flat enumeration on small binary instances, then use it in the incidence recurrence. Start with two or three branches, ranks 9–21, core dimensions 2–7, and q = 2,3,4,5,8. Use exact Sturm counts on Γ rather than a fixed separator. For any hit, report the field and all dimensions, the exact H*, its square-free degree, and a strictly smaller whole-line Sturm count."
  }
}
