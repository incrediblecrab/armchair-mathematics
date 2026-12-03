{
  "action": "deepen",
  "reason": "The ternary weights have a reflection symmetry that eliminates every odd moment exactly. This gives a one-vector search for an invariant subspace of W without estimating decoder norms. Success would settle the model, not `answer_P`.",
  "direction": "bound",
  "hypothesis": {
    "idea": "On ℤ₃ set B(f,g)=∫f(a)g(−1−a) da. Seek a nonzero x with B(x,W^(2k)x)=0 for every k≥0.",
    "why": "The identity w(−2−a)=−w(a) gives B(Wf,g)=−B(f,Wg). Since B is symmetric, B(x,W^n x)=0 automatically for odd n. If the even moments also vanish, the nonzero continuous functional B(x,·) annihilates the closed cyclic subspace of x, making it proper.",
    "compute": "Compute the even-moment quadratic forms on residue cylinders. Start with a unit cylinder vector solving a finite horizon, then bound the least norm change needed at a deeper cut to double that horizon while preserving the old zeros. Seek a sequence of unit solutions with summable changes: its norm limit remains a unit vector and retains every moment equation. Independent finite-horizon solutions or a weak limit do not suffice."
  }
}
