import RainbowPetersen.Main
import RainbowPetersen.Sanity
import RainbowPetersen.Audit

/-!
# A lower bound 6t + 3 for singleton rainbow 3-domination of P(6t, t), t ≡ 3 (mod 6)

Root module. `RainbowPetersen/Main.lean` proves that for every t with t % 6 = 3, every singleton rainbow 3-dominating function of the generalized Petersen graph P(6t, t) has weight at least 6t + 3 (`singleton_rainbow3_lower_bound`), the lower half of Conjecture 1 of Erveš and Žerovnik (Symmetry 13 (2021) 1860). The upper bound 6t + 6 is not proved here.

`RainbowPetersen/Sanity.lean` shows that the same bound fails at t = 1, where P(6, 1) has such a function of weight 6 (`bound_fails_at_t1`).

`RainbowPetersen/Audit.lean` fails the build if a listed theorem depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
