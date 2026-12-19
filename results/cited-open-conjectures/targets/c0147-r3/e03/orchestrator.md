{
  "action": "deepen",
  "reason": "The all-k test settled two individual shapes. A single Schur Gram matrix serves every shape of a fixed size, so the next search can cover all 30 partitions of nine rather than guess which shape is most likely to fail.",
  "hypothesis": {
    "idea": "Test whether any size-nine Schur coefficient is negative, starting with μ=(4,3,1,1) and (4,3,2) but covering every μ, λ and k.",
    "why": "Integrality and simultaneous inversion of q and t bound the bidegree of each numerator B=[s_λ]J_μ by A=Σ arm(c) and T=Σ(leg(c)+1). Thus exact interpolation followed by the band-and-gap test is finite and needs no guessed cutoff on k.",
    "compute": "Recover the numerators by exact Gram–Schmidt from (2.1) in a dominance-compatible Schur order, multiplying each monic result by (1.1). Check k≤A by exact division. For k>A, use forward differences through total order eight at band starts and in gaps. If a Newton difference is negative, test the actual coefficient on that window; the difference itself is not a witness. Verify any negative hit independently by specializing (2.1) at its k and recomputing the claimed [q^d s_λ] exactly. Report any uncertified windows separately from proven nonnegative ones."
  }
}
