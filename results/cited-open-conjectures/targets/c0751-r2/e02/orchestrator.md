{
  "action": "deepen",
  "reason": "A generic planar projection of any counterexample preserves all secant parallelisms. The earlier searches prescribed two projections; fixing just one and solving for every compatible height is less restrictive.",
  "hypothesis": {
    "idea": "One of the planar all-even templates admits a noncoplanar, parallelism-preserving lift with all plane counts even. Test S₈, S₁₀, S₁₄, S₁₆, S₁₈ and Paley p=47.",
    "why": "The height equations are linear. Even if a generic lift fails, an exceptional height can make additional projected values coincide and change an odd count to even.",
    "compute": "For each template aᵢ, solve hᵢ−hⱼ=λ(hₖ−hₗ) exactly whenever aᵢ−aⱼ=λ(aₖ−aₗ), and quotient out affine heights. Discard zero-dimensional quotients. Test a generic height in each remaining space. If lifted secants d,e give an odd count at d×e, any successful specialization must put some previously outside secant f into span(d,e). Branch on det(d,e,f)=0: this is linear in the heights, so each branch lowers dimension. Exclude the zero lift. For any survivor, report exact coordinates and distinct-dot-product counts covering generic normals, single-secant normals and every cross-product normal."
  }
}
