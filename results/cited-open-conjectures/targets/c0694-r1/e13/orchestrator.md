{
  "action": "deepen",
  "reason": "The degree-64 witness passes the one-center test but fails a necessary two-center test: its even part has a negative Fourier coefficient at shape A. A single root may have that coefficient; the average over all roots cannot, because it is a squared norm. Test whether any class distribution survives this distinction before searching for individual centers.",
  "hypothesis": {
    "idea": "At n=64, Fourier positivity of the pair distribution, combined with integer occupancy bounds for cosets, may rule out a complement without assuming it has any symmetry.",
    "why": "Let f(g) be the fraction of e in E for which eg is in E, averaged over conjugates of g. In the normalized-character expansion f=Σρ wρ χρ/χρ(1), every wρ is nonnegative by the squared Frobenius norm formula. The cover fixes the trivial and sign weights at 1/4032 each; every other nonzero weight must have content sum zero. The previous witness instead uses a negative multiple of χ_A, which survives restriction to even permutations because A is self-conjugate.",
    "compute": "Solve an exact rational LP in the 4,488 content-zero weights. Impose f(1)=1, f(3)=f(2,2)=0, conjugate-shape weights equal, and 0≤f≤1, adding cycle types as violated. For each Young subgroup H containing an odd permutation, put μ=|H|/4032 and r=μ−floor(μ). Integer occupancy m of a uniformly chosen H-coset gives μΣ_{h∈H}f(h)=E[m²]≥μ²+r(1−r), after averaging conjugates of H. Compute each row from dim(Vρ^H) by Young’s rule. Seek a short rational infeasibility certificate; if feasible, verify the weights on every cycle type and report only a surviving relaxation, not a tiling."
  }
}
