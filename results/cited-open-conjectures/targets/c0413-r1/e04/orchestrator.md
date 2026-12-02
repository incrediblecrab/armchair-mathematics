{
  "action": "deepen",
  "reason": "Search the full A₅ conjugation quandle with mixed conjugacy classes. Fixing an involution symmetry and a direction in each active representation turns idempotency into an exact integer linear system. With all constituents active, there are 14 rational coefficient variables and at most 7 scalar constraints. Each lattice test covers coefficients of unbounded height.",
  "hypothesis": {
    "idea": "An augmentation-zero idempotent is fixed by H=⟨(12)(34)⟩ and uses a mixture of irreducibles. For each active irreducible V of dimension 3, 3′, 4 or 5, choose a line D_V in V^H. The fixed-space dimensions are 1, 1, 2 and 3, so only the last two lines need searching.",
    "why": "Let L be the intersection of ℤ[A₅] with the span of all F(D_V), over all active V and equivariant maps F:V→ℚ̄[A₅] for the conjugation action. Every u in L has zero sum on each conjugacy class. If ρ_V(u)=Σ_g u_gρ_V(g) fixes D_V pointwise for each active V, equivariance gives T_u u=u. These conditions are linear in u; they do not require any constituent to produce its own eigenvalue 1.",
    "compute": "Enumerate Galois-stable active subsets, keeping 3 and 3′ paired. In the five-letter and six-Sylow-5 sum-zero models, enumerate H-fixed primitive line generators by increasing coordinate height. Compute the saturated lattice L, impose the fixed-vector equations in exact rational coordinates, and test integer membership by Smith normal form. For a hit, output the coefficients indexed by permutations and independently verify nonzero support, sum zero, and all 60 coefficients of the quandle square."
  }
}
