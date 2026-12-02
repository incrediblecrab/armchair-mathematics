{
  "action": "synth",
  "reason": "A common substitution can introduce a counterexample only in the odd-index family (u,2u). Indeed, if the stripped base H is primitive and irreducible, then H(0)=2. Its 2-adic Newton polygon drops from height 1 to 0 at the first odd coefficient, giving a root that is a uniformizer in its local field. Eisenstein there shows H(x^d) is irreducible for every d. The remaining case is content 2: for distinct indices, equality of the cyclotomics modulo 2 forces the indices to be u and 2u with u odd. Earlier rounds tested only selected subfamilies of this exception.",
  "hypothesis": {
    "idea": "Search the content-2 family across odd squarefree radicals r, testing every possible lift prime rather than extending one prime sequence.",
    "why": "Write Φ_r(x)+Φ_{2r}(x)=2E_r(x²), and let C_r be E_r stripped of cyclotomics. For indices (rL,2rL) with rad(L) dividing r, the stripped sum is exactly 2C_r(x^(2L)). If C_r is irreducible, Capelli reduces all lift heights to testing whether a root is a p-th power for p dividing 2r; there is no fourth-power exception because L is odd.",
    "compute": "Enumerate odd squarefree composite r with φ(r)≤2000, prioritizing untested radicals. Strip and factor E_r exactly, skipping constant cores. For each irreducible core and p dividing 2r, seek a prime ℓ≡1 mod p and a simple root t of C_r modulo ℓ with t^((ℓ−1)/p)≠1. This certifies a non-power without factoring a large composition. For unresolved cases, factor C_r(X^p) exactly in increasing degree. Verify any split against the original pair: (r,2r) for a base or p=2 split, and (rp,2rp) for an odd-p split. Report the cyclotomic product and two positive-degree noncyclotomic factors; a missing modular witness is not a hit."
  }
}
