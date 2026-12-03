[
  {
    "idea": "Look for a dense idempotent with coefficients in [−3,3] on the nonmedial latin tables of orders 15, 21 and 33.",
    "why": "Under any projection π to a medial quotient, an augmentation-zero idempotent must map to zero. Thus its coefficients sum to zero on each fiber, even if its support is large. It must also be nonzero modulo every prime: if p divides every coefficient of u=u², iteration forces u=0.",
    "compute": "Filter the connected-quandle tables for latinity and a failed medial identity. Latin tables have distinct columns, so their canonical retractions are isomorphic to themselves. Compute the largest medial quotient by congruence closure of the medial identities. For each prime p dividing the order, start with V=ker(F_p[π]) and replace V by the span of all products of basis vectors of V until stable. Discard the table if V reaches zero. For survivors with binary stable dimension at most 18, enumerate its mod-2 idempotents and lift to mod 4 and 8: a lift a+2^k h requires ah+ha−h=(a−a²)/2^k mod 2. Enforce the fiber sums at each lift.",
    "progress_signal": "A zero stable space excludes the entire table at every coefficient height. Each mod-8 survivor has at most one representative in the proposed box; publish the full table and vector only if its integer square equals that vector, its sum is zero, and it is nonzero."
  },
  {
    "idea": "Test the conjugacy class of the field automorphism F in Sz(8)⋊⟨F⟩ and PSL₂(32)⋊⟨F⟩, looking for a witness constant on two centralizer orbits and zero elsewhere.",
    "why": "Unlike the full conjugation quandle, these classes pass a first latin obstruction: F has order 3 or 5 respectively, coprime to the order of the simple group, so no other conjugate of F commutes with F. This does not guarantee latinity, but one row decides it exactly.",
    "compute": "Enumerate C=F^G and hash yFy⁻¹ for y in C. Reject on the first collision; otherwise every row is bijective by conjugacy. Check nonmediality. Take the 20 shortest orbits of C_G(F) on C. For each distinct pair A,B, set w=(|B|1_A−|A|1_B)/gcd(|A|,|B|), where 1_A is the orbit indicator. Test w²=w and w²=−w by tallying ordered conjugation products on its support. These signs exhaust the primitive augmentation-zero vectors supported on, and constant on, that pair.",
    "progress_signal": "A row collision rules out the whole class, not merely the orbit ansatz. A square equal to ±w gives the corresponding integral witness ±w; then export the full conjugation table and its coefficient histogram."
  },
  {
    "idea": "Construct translation-invariant latin tables of orders 51 and 57 from nonlinear permutations, and search them for a signed trade with two or three positive and equally many negative entries.",
    "why": "On Z/n, the rule x*y=y+f(x−y) gives latin rows and columns if f and t↦t−f(t) are permutations. Translation symmetry lets one positive entry be anchored at 0 without assuming the witness itself is symmetric. Nonlinearity alone does not establish nonmediality.",
    "compute": "Use (n,h)=(51,5),(57,2). Enumerate f fixing 0 and commuting with multiplication by h by permuting equal-length cycles and choosing their rotations: only 49,152 and 69,984 choices, respectively. Test the two permutation conditions and f(y+f(x−y))=f(y)+f(f(x)−f(y)) for every x,y; translation gives full right distributivity. Discard medial tables. On each survivor enumerate disjoint P,N of size 2, then 3, with 0 in P, modulo the multiplier symmetry. Tally H_AB(z)=#{(a,b) in A×B : a*b=z}.",
    "progress_signal": "The exact hit condition is H_PP+H_NN−H_PN−H_NP=1_P−1_N at every entry. A hit supplies the full generated table and u=1_P−1_N directly. Exhausting the permutation screen with no nonmedial table instead rules out that entire table construction for the tested parameters."
  }
]
