{
  "action": "synth",
  "reason": "The remaining split exceptional parabolics can be tested exactly in one torus enumeration per group. The key is to match semisimple classes across torus types: a torus that does not embed in a Levi can still contain elements conjugate into that Levi.",
  "hypothesis": {
    "idea": "Test every maximal parabolic of E₆(2), E₇(2), and E₈(2) by computing which semisimple classes occur in each Levi.",
    "why": "For g=su, g fixes a parabolic of type i exactly when s is conjugate into its Levi Lᵢ. Indeed, once s lies in Lᵢ, its connected centralizer intersects the parabolic in a rational parabolic containing a Sylow 2-subgroup of the finite centralizer. Thus u can be conjugated into it while keeping s fixed.",
    "compute": "For each Weyl class representative w, enumerate T_w=ker(2w−1) on the cocharacter lattice modulo integral translations. Fold each torus point into the fundamental affine alcove to obtain its semisimple class key. Add 1/(|C_W(w)|·|T_w|) to that key's mass, and mark the key for every node i such that the W-class of w meets W(Lᵢ). Only after all tori are processed, sum the masses of keys unmarked for each node: this is its exact δ. First reproduce 109708076/272449359 for E₆(2)/P₁, then report the minimum and the sign of 325D−89|G| for each group."
  }
}
