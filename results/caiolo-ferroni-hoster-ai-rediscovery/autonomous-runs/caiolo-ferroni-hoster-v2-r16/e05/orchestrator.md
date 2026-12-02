{
  "action": "deepen",
  "reason": "Duals of simple rank-three matroids offer a high-rank search controlled by just a line-size histogram. Unlike another field-size sweep, this tests nonrepresentable matroids too, and a common-separator result could exclude an entire corank-three class at each tested size.",
  "hypothesis": {
    "idea": "Test whether mixing long and short lines in a rank-three matroid can make its dual Chow polynomial lose real-rootedness. A concrete family is an affine plane of order q with k fresh points added to one line, declaring every otherwise uncovered pair a two-point line.",
    "why": "In a permutation of a simple rank-three matroid, the first two elements determine a line, and the third rank jump occurs at the first element outside it. Thus rank-word counts depend linearly on the line histogram. Duality reverses and complements rank words. Since flag-chain counts are linear in rank-word counts and H* is linear in flag-chain counts, one-long-line models suffice.",
    "compute": "Fix n. Let D₂=H* of the dual of U(3,n), and let Dℓ be the corresponding polynomial when exactly one line has size ℓ>2. Compute these by CH=A, grouping flats by counts inside and outside the distinguished line. For bℓ lines of size ℓ, use D=D₂+Σ bℓ(Dℓ−D₂); first cross-check this identity by direct flat enumeration on small mixed examples. At fixed n, test common separators for the gamma polynomials of Vℓ=D₂+[binom(n,2)/binom(ℓ,2)](Dℓ−D₂), including V₂=D₂: every realizable D is their convex combination with weights bℓ binom(ℓ,2)/binom(n,2). If separation fails, test realizable histograms, starting with the enlarged affine line. Report a counterexample only with explicit lines and an exact Sturm deficit for the square-free part of D."
  }
}
