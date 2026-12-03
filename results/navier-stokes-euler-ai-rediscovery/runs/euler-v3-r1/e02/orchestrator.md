{
  "action": "deepen",
  "reason": "Close the zero-helicity gap in the exact self-similar analysis. Rapid decay gives a vorticity estimate that does not require conservation of energy or helicity. It can exclude this blowup mechanism, though not general blowup.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove in Lean that a shrinking exact Euler profile with admissible velocity U, spatial exponent b > 0, and a+b=1 must vanish.",
    "why": "Set Ω=curl U, B(x)=b x+U(x), and M=supₓ ‖DU(x)‖. The profile equation gives (B·∇)Ω=DU(Ω)−Ω and div B=3b. Rapid decay makes ∫|Ω|^q finite for every q>0. Integration by parts should give 3b ∫|Ω|^q ≤ q(1+M) ∫|Ω|^q. Choosing 0<q<min(1,3b/(1+M)) forces Ω=0; then U is harmonic and decays, so U=0.",
    "compute": "Formalize the integral inequality first, assuming the displayed vorticity equation. To avoid differentiating |Ω|^q at zeros, use Fε=(|Ω|²+ε²)^(q/2)−ε^q with ε>0. Both Fε ≤ |Ω|^q and |B·∇Fε| ≤ q(1+M)|Ω|^q hold pointwise. A cutoff on R≤|x|≤2R has derivative O(1/R), while B is O(R) there, so its error is bounded by an integrable tail. Send R→∞ and then ε→0. Finally derive the profile identity by taking curl of Euler under the ansatz."
  }
}
