[
  {
    "idea": "Test G₂(4) on the 416 cosets of its Hall–Janko subgroup J₂.",
    "why": "J₂ contains elements of orders 7 and 15 but none of orders 13 or 21. In G₂(4), the generators of the cyclic tori of orders 13 and 21 contribute exactly 2/13 + 2/21 = 68/273 in missed mass: each torus has normalizer six times its order. This leaves an exact gap of 13/525 below the proposed bound.",
    "compute": "Use the degree-416 ATLAS permutation representation. For each G₂(4) class representative, count fixed points on the 416 letters and record the class size. Sum the sizes of the zero-fixed-point classes and divide by 251596800. This tests the actual embedding without inferring class membership from element orders.",
    "progress_signal": "Remove the order-13 and order-21 classes from the zero list. The action is a counterexample exactly when the remaining zero classes have total mass strictly less than 13/525."
  },
  {
    "idea": "Test PSLₙ(q) on projective points for 3 ≤ n ≤ 24 and q in {3,4,5,7,8,9,13,16}, prioritizing n divisible by q−1.",
    "why": "PSL₃(4) on 21 points already gives 2/7: a determinant-one cubic matrix misses every point exactly when it is irreducible, and the norm-one torus gives (21−3)/(3·21). This is above 89/325, but it isolates a determinant effect worth testing in higher dimensions. Unlike the plane action, fixing a point requires just one scalar eigenvalue.",
    "compute": "Use Möbius inversion on scalar eigenspaces in SLₙ(q); central scalars do not affect the action. Start T[0,1]=1. For each nonzero field scalar λ, choosing dimension k adds k to the total K, multiplies the determinant index d by λᵏ, and multiplies the weight by aₖ=(−1)ᵏ/∏_{j=1}ᵏ(qʲ−1), with a₀=1. Accumulate in a fresh table truncated at K=24. For dimension n the exact δ is Σ_{K<n,d}T[K,d]+(q−1)T[n,1]: a nonempty complement can supply any determinant, whereas at K=n the prescribed determinant must be one.",
    "progress_signal": "Recover 2/7 at (n,q)=(3,4), then report the minimum as a reduced fraction with its parameter pair. Keeping the K=n contribution separate shows exactly how much the determinant condition changes the answer."
  },
  {
    "idea": "Test Co₁ on the 8,386,560 nonsingular vectors of the binary Leech lattice module, a single orbit with stabilizer Co₃.",
    "why": "Every odd-order element with a nonzero fixed space fixes a point of this particular orbit: its fixed space is nondegenerate for the polar form and therefore contains a nonsingular vector. In particular, both order-23 classes are covered, since ord₂₃(2)=11 and 11 does not divide 24. This gives a reason to test this orbit without pooling it with either singular-vector orbit.",
    "compute": "On V=Λ/2Λ use Q(x)=(x,x)/2 mod 2. For each Co₁ class representative on V, compute a basis of ker(g−I). The class is missed exactly when Q vanishes on every basis vector and the polar form vanishes on every pair of basis vectors. Sum 1/|C_Co₁(g)| over the missed classes. An alternative using only character tables is to take the complement of the stored Co₃-to-Co₁ class-fusion image.",
    "progress_signal": "Produce the missed Co₁ class labels and their centralizer orders, with neither order-23 class on the list. Their reciprocal sum is an exact certificate on this orbit; only a sum strictly below 89/325 refutes the bound."
  }
]
