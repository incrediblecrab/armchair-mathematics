{
  "action": "deepen",
  "reason": "The prime cyclic shadow can be tested for arbitrary real heights at once, rather than one Fourier mode at a time. A binary rank computation identifies exactly which primes need the more expensive chord-pairing search.",
  "hypothesis": {
    "idea": "For the quadratic-residue mask I at primes p ≡ 15 mod 16, the matching-independent slope constraints may have rank |I|−3, forcing every candidate lift to be planar. Search first for rank exceptions, where a nonaffine lift could survive.",
    "why": "At each chord center, an all-even lift must pair chords of equal spatial slope. Reduce those equality rows modulo a prime above 2 and sum them: every chord occurs once, so the resulting row is independent of the pairing. Rank |I|−3 therefore forces every characteristic-zero pairing system to have only affine height solutions; a normal to the lifted plane then gives m=1. A rank deficit alone certifies nothing.",
    "compute": "Start at p=79 and sweep primes through 5000. Let ω be a primitive pth root in characteristic two, x_i=ω^i, and s_a=Σ_{i∈I}x_i^a. These are bits because doubling preserves I. Fourier-transform the center rows by chord product x_i x_j and use Vandermonde height columns z_i=x_i^k. The resulting binary matrix has T[a,0]=T[a,1]=0 (every center has even chord count) and T[a,k+2]=T[a+1,k]+s_a s_{a+k+1}+s_{2a+k+1}, with indices on a modulo p and 0≤k+2<|I|. Both basis changes preserve rank. At deficient primes, pin three heights and branch on actual same-center chord pairings, pruning branches of full pinned rank. For any explicit nonaffine survivor, compute m exactly for generic normals, one-secant normals, and cross products of nonparallel secants before claiming a counterexample."
  }
}
