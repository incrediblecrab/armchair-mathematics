{
  "action": "extremes",
  "reason": "Target dimension three, the smallest hive-fiber dimension that rules out both laws regardless of where the three unit hives lie. On the relative interior of a Horn face, fiber dimension is constant. This permits an unbounded-size search without enumerating vertex bases.",
  "hypothesis": {
    "idea": "Start in rank eight: give λ and μ three constant blocks each, with block sizes permuting (3,3,2), and ν four blocks of size two. The three partial-flag dimensions are 21, 21 and 24; their sum minus dim(PGL₈) is 3. This suggests the target dimension but does not certify it.",
    "why": "On each face of verified fiber dimension at least three, it suffices to test the minimal integral relative-interior boundaries under addition of integral face boundaries. Saturation and hive addition make the unit count nondecreasing under such addition. The base-one and base-two stretching theorems exclude counts below three everywhere in that relative interior, so a coefficient-three hit cannot be lost in the reduction.",
    "compute": "Normalize λ₈=μ₈=0 and retain the divisibility condition that makes ν₈ integral. Project the hive cone to the seven block gaps. For each face, compute fiber dimension exactly at a rational relative-interior boundary. On qualifying faces compute the minimal interior boundaries by a Hilbert-basis calculation: homogenize primitive facet inequalities as ℓᵢ(b)≥t with t≥0 and take height-one generators in the trace lattice. Enumerate unit LR tableaux there. For any count of three, retain the partitions and tableaux and compute exact dilation counts until one exceeds both proposed values."
  }
}
