[
  {
    "idea": "Test PSU₆(2) on the 6336 cosets of Sp₆(2), then test the analogous embedding Sp₁₂(2) in PSU₁₂(2).",
    "why": "In degree 6336, 11 is the only prime dividing the ambient order but not the stabilizer order. There are also three chances for a projective class to meet the stabilizer: a unitary matrix need only be conjugate to a scalar multiple of a binary symplectic matrix. This is neither a line action nor a frame action.",
    "compute": "For d=6,12 take S=SU_d(2) with Hermitian form given by the standard binary symplectic matrix, and H=Sp_d(2). Enumerate the H-class representatives h and the three scalars z in Z(S). Bucket the matrices zh by elementary divisors, then deduplicate within each bucket by S-conjugacy, not full unitary conjugacy. For each surviving x add |S|/|C_S(x)| to M. The exact projective derangement proportion is 1−M/|S| because the calculation counts the full preimage of the covered elements.",
    "progress_signal": "At d=6, independently compare the covered mass with the Sp₆(2) → PSU₆(2) character-table fusion. A list of distinct lifted classes and centralizer orders with 325M>236|S| certifies a counterexample."
  },
  {
    "idea": "Test centralizers of prime-order elements in the sporadic groups O'N, Ly and Th, starting with their unique involution classes.",
    "why": "When all subgroups of order p are conjugate, every element of order divisible by p fixes a coset of H=C_G(t), where t has order p. Many elements of order coprime to p can fix a coset too. Their contribution is determined exactly by ambient centralizer orders, without a subgroup fusion.",
    "compute": "For each of the three ordinary character tables, retain a prime p if the powers t¹,…,tᵖ⁻¹ of one representative meet every order-p class. For each retained pair compute D by summing the sizes of exactly those ambient classes whose centralizer order is not divisible by p. Indeed, g fixes a coset precisely when C_G(g) contains a conjugate of ⟨t⟩; the power-map test makes this equivalent to p dividing |C_G(g)|.",
    "progress_signal": "One table pass gives an exact D for every retained pair. Record p, the missed class labels and 325D−89|G|. A negative entry needs no further embedding computation; a nonnegative entry excludes that action, not the action on cosets of the potentially larger normalizer."
  },
  {
    "idea": "Test the exceptional Fischer subgroup Fi₂₂ in G=²E₆(2), acting on G/Fi₂₂.",
    "why": "This reverses the role of Fi₂₂ in the logged searches: it is the stabilizer, not the ambient group. Its order contains every ambient prime except 17 and 19, and its embedding is not a parabolic action to which the split E₆ point bound transfers.",
    "compute": "Use the ordinary character tables for Fi₂₂ and ²E₆(2). First sum ambient class sizes at orders absent from Fi₂₂. If that does not exclude the action, take the stored subgroup fusion and sum the sizes of ambient classes outside its image. If no fusion is stored, enumerate table-compatible fusions: a common missed mass is exact because an embedding exists, but differing masses require identification of the actual embedding.",
    "progress_signal": "The decisive output is the missed class list and its sum D for an actual fusion, or a common D across all compatible fusions. Compare 325D with 89|G|; a negative margin from just one unverified fusion is not a counterexample."
  }
]
