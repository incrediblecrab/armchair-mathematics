{
  "action": "deepen",
  "reason": "A cyclic symmetry makes it possible to test nonplanar sets across many primes without enumerating point-by-point extensions. Within this family, even a negative result can be certified by an exact orbit count.",
  "hypothesis": {
    "idea": "Test sets consisting of the origin and one diagonal cyclic orbit: S={0}∪{(t^a,t^b,t^c):t∈F_p^×}. Look for exponents for which many different chord ratios yield the same orbit of directions.",
    "why": "Under diag(t^a,t^b,t^c), directions from the origin form the orbit of [1:1:1]. Every other direction belongs to the orbit of [r^a−1:r^b−1:r^c−1], where r is the ratio of the two parameters. Thus one representative per ratio suffices. In particular, if gcd(p−1,b−a,c−a)=1, the origin already gives p−1 directions: two distinct directions outside that orbit rule out the candidate immediately.",
    "compute": "Start with every prime 19≤p≤127. Enumerate distinct exponent triples modulo p−1 with gcd(p−1,a,b,c)=1, up to coordinate permutation and common multiplication by a unit. The gcd condition gives p distinct points; distinct exponents give rank three by linear independence of the three characters. Merge the projective orbits of the representatives above, counting each orbit once and stopping when the total exceeds p. For any survivor, independently enumerate all point pairs, normalize differences by their first nonzero coordinate, and report the full direction list and a nonzero affine-frame determinant."
  }
}
