{
  "action": "swarm",
  "reason": "Sperner’s theorem settles n = 2d and n = 2d+1, since the conjectured bound is then the largest level size. Start exact searches at n = 2d+2, while also testing constructions that need larger n.",
  "hypothesis": {
    "idea": "Search unrestricted families for small parameters, two-block symmetric families for larger parameters, and local trades that replace some d-sets by more sets of other sizes.",
    "why": "The full d-level attains equality. Local trades test how it might be beaten; unrestricted search avoids assuming that a counterexample must resemble it or have symmetry.",
    "compute": "For fixed (n,d), use Boolean variables x_A, impose x_A+x_B≤1 for A strictly contained in B, and require at least binom(n,d)+1 selected sets. For each (d+1)-set S, require some T⊆S for which every x_A with A∩S=T is zero. This is an exact VC constraint because shattering is downward closed. Start with (6,2), (7,2), and (8,3). For any witness, independently enumerate its members, check incomparability, and record a missing trace for every S."
  }
}
