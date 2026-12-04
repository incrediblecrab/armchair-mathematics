{
  "action": "deepen",
  "reason": "Target frequency escape on one classical branch. The stationary examples can start with an active high-frequency band; they do not explain how a solution from one fixed admissible datum first builds that band. A first-passage estimate tests this distinction without assuming that the terminal trace retains all the energy.",
  "direction": "P",
  "hypothesis": {
    "idea": "Track the signed energy flux that precedes each detected frequency, not just the vorticity measured in the terminal window.",
    "why": "Detection at frequency λ in a window of length δ forces band energy at least h = c²/(Cδ²λ⁵) by Bernstein. For fixed admissible data the initial energy above λ/4 is smaller than h/2 for all sufficiently large λ, even when h tends to zero.",
    "compute": "Choose a smooth low-pass S below the detected band and set H = (‖u‖₂² − ‖Su‖₂²)/2. Between the last crossing of h/2 and the first crossing of h, the time integral of −∫∇Su : [S(u⊗u) − Su⊗Su] is exactly h/2. Decompose this signed integral by input frequency, cancel uniform advection, and test whether transfers at intermediate bands force earlier crossings with a nonsummable time cost. Account for overlap before adding passage times. If the resulting estimates permit a summable cascade, exhibit the compatible scale and time sequence and identify the signed interaction they fail to control."
  }
}
