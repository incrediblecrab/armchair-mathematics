{
  "action": "swarm",
  "reason": "The odd residues together with the class 4 mod 8 attain 5/8 for every n ≥ 3. Search both for a small counterexample and for a systematic way to gain one element over this construction.",
  "hypothesis": {
    "idea": "Deleting a few odd residues may unlock strictly more even residues, possibly after lifting an extremal set to a larger modulus and choosing different representatives in its fibers.",
    "why": "If all odds are retained, any selected b ≡ 2 mod 4 gives a cube with x = y = z = b/2. The selected multiples of 4 must also be sum-free: two of them and any odd residue otherwise give a cube. Thus a counterexample must trade odds for evens.",
    "compute": "In parallel: (1) run exact hypergraph independent-set searches for N = 8, 16, 32, 64, targeting 5N/8 + 1 and retaining edges from repeated generators; (2) at larger powers of two, fix a small number r of odd deletions and optimize the even part; (3) lift small extremizers to modulus 2N and search for profitable exchanges that split fibers. Certify any candidate by listing A and computing L_x = A ∩ (A − x) for every x ∈ A: the exact cube-free criterion is Σ_{x∈A} |L_x ∩ (L_x + L_x)| = 0, with all operations modulo N."
  }
}
