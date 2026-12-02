{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. At (51,5), however, the 6,155-profile search tested only a sufficient condition for excess. The KdV recurrence used at genus 50 can test the full intersections without that filter.",
  "hypothesis": {
    "idea": "Test whether any genus-51 profile with at most three exponents above 2 has denominator divisible by 5^26.",
    "why": "The predicted exponent stays at 25 from genus 50 to 51. One full genus-51 calculation showed cancellation between a handle and a join; the filtered search does not establish that cancellation for profiles with join coefficients prime to 5.",
    "compute": "Enumerate 0≤r≤3 and sorted d_1,…,d_r≥3 with m=150−Σ(d_i−1)≥0. For I=⟨τ₂^m∏τ_{d_i}⟩₅₁, compute T₁₀₂I modulo 5^(ν₅(T₁₀₂)−25) by KdV. A nonzero residue certifies excess: verify that profile independently and report its exact valuation. If all residues vanish, exclude the whole layer, not all of genus 51."
  }
}
