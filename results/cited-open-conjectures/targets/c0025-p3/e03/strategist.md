[
  {
    "idea": "Test the degree-1600 and degree-2304 actions of the Tits simple group T, with stabilizers PSL₃(3):2 and PSL₂(25), respectively.",
    "why": "Both stabilizers contain a Sylow 13-subgroup, so their conjugates cover both order-13 classes. Those classes alone contribute 2,764,800 derangements in the degree-2925 equality action. The question is whether the new stabilizers lose more elements of other orders than they recover.",
    "compute": "For each embedding, first sum the T-class sizes of orders absent from the stabilizer. If that sum is below 4,921,344, use the class fusion for the actual embedding, not a merely possible fusion. Sum the sizes of T-classes outside its image, counting each class once. Alternatively, evaluate ATLAS class representatives in the indicated permutation action and sum the sizes of classes moving every point.",
    "progress_signal": "An absent-order sum of at least 4,921,344 rules out that embedding immediately. An exact missed-class list totaling at most 4,921,343 certifies a counterexample, since |T| = 17,971,200."
  },
  {
    "idea": "Test PSp₄(q) on unordered decompositions V = U ⊥ U⊥ into two nondegenerate symplectic planes, for q = 3, 5, 7, 9.",
    "why": "An element can fix a decomposition without fixing either plane: it can interchange them. Those elements are counted as derangements in the individual-plane action but not here. The largest proposed action has only 3,321 decompositions.",
    "compute": "List the nondegenerate planes in the natural four-dimensional module and pair each with its perpendicular. For each Sp₄(q)-class representative g, first test whether gU = U for any plane. Among representatives failing that test, only those of trace zero need a swap test: a map interchanging complementary summands has zero diagonal blocks. Test whether gU = U⊥ for any U. Sum the class sizes failing both tests to obtain M.",
    "progress_signal": "The mass of nonzero-trace classes fixing no plane is an immediate lower bound; stop if it reaches 89|Sp₄(q)|/325. Otherwise the swap tests give the exact projective derangement count M/2, since both central scalars fix every decomposition. A violation is exactly 325M < 89|Sp₄(q)|."
  },
  {
    "idea": "Test PSU_d(q) on nonsingular lines at maximal determinant resonance: d = q+1 for q = 3, 4, 5, 7, 8.",
    "why": "Multiplying a unitary matrix by a norm-one scalar preserves its fixed lines. In these dimensions it also preserves its determinant, so the coprime argument cannot identify the determinant-one proportion with the full unitary average.",
    "compute": "Set r=q+1 and work modulo x^r−1, truncating at degree d in u. Form A(t)=Σπ t^|π|/cπ over partitions, where cπ=q^(Σᵢ(π′ᵢ)²)∏ⱼ∏ᵢ₌₁^{mⱼ(π)}(1−(−q)^(−i)); form B(t) by omitting partitions with a part 1. Set T=1+(1+x+⋯+x^(r−1))u/(r(1−u)). The exact proportion is δ=r[u^d x^0] T∏ₖ₌₀^{r−1} B(ux^k)/A(ux^k). Here T records unrestricted determinants; each factor replacement excludes size-one Jordan blocks for one norm-one eigenvalue, precisely the blocks yielding a nonsingular eigenline.",
    "progress_signal": "With B replaced by A the extraction must return 1. With the restriction restored, D=|PSU_d(q)|δ must be integral because central scalars act trivially on lines. Report the parameter, coefficient and D if 325D < 89|PSU_d(q)|; otherwise the five exact fractions exclude these parameters."
  }
]
