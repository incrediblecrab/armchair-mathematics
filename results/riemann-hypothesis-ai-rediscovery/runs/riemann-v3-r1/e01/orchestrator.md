{
  "action": "deepen",
  "reason": "`P` is definitionally the Riemann hypothesis. Neither direction is established. A useful first target is an exact reduction that isolates where a counterexample must occur.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove `P ↔ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0`.",
    "why": "Nonvanishing for `1 ≤ s.re` away from the pole excludes the right boundary and exterior. The functional equation reflects any nontrivial zero left of the critical line to one on the right.",
    "compute": "In Lean, first prove that a nontrivial zero with `s.re < 1 / 2` gives a zero at `1 - s`, treating `s = 0` separately and using the trivial-zero exclusion at the gamma poles. Combine reflection with right-side nonvanishing to prove the equivalence. This leaves nonvanishing in the open half-strip unresolved."
  }
}
