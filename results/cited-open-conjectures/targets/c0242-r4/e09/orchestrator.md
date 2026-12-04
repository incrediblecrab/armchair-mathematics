{
  "action": "deepen",
  "reason": "The periodic searches restricted the number or arrangement of occupied residues. Four consecutive zero differences give a way to test every Boolean mask of a fixed period and to bound the dimensions that need computation.",
  "hypothesis": {
    "idea": "Test whether any profile of period m≤96 has deficit at least four at n>8192, without assuming reflection or sparse support.",
    "why": "Put N=n−3 and z=exp(2πi/m). For mask b with Fourier coefficients A_r, the four required zeros are Σ_r A_r(1−z^r)^N z^(ir)=0 for i=0,1,2,3. Thus z^(ir) can be replaced by any cubic P(z^r). Choose a leading active frequency r by |1−z^r|. Use the roots of P to remove its conjugate, if distinct, and the next-largest active conjugate pair. Every remaining term then has strictly smaller exponential base. The nonzero algebraic integer A_r has absolute norm at least one, giving a mask-independent lower bound on its magnitude and hence a finite cutoff on N.",
    "compute": "For each m, bound the cutoff over possible leading frequencies using certified inequalities; sharpen the norm bound with Σ_{r≠0}|A_r|²≤m²/4 for the unnormalized transform. Start with the smallest period whose cutoff exceeds 8192. For each surviving dimension, fold the four difference rows modulo the period and search their modular kernel for sign masks: an all-odd lattice vector of squared norm m has every entry ±1. Discard constant masks. For any hit, expand the profile and report its support and all four exact integer moments."
  }
}
