{
  "action": "swarm",
  "reason": "The first round excluded several infinite families but did not report a systematic class-table search. That search can decide many remaining actions exactly, while parallel calculations target small-field exceptions where class fusions may be unavailable.",
  "hypothesis": {
    "idea": "Search all available primitive permutation characters of simple groups, while independently testing the Suzuki-Levi parabolic of ²F₄(8), both maximal parabolics of ³D₄(2), and F₄(q) on cosets of B₄(q) for q = 2, 3, 4.",
    "why": "The first two exceptional groups test twisted actions missed in round one. The F₄ family has a specific reason to check small fields: W(F₄) acts as S₃ on the three cosets of W(B₄), with derangement proportion 1/3. That is a search heuristic, not a bound for the finite group.",
    "compute": "For each certified coset character χ = Ind_H^G(1), sum the sizes of exactly the G-classes where χ vanishes to obtain D, then test 325D < 89|G| using integers. Where χ is unavailable, first sum classes whose orders do not occur in H; if that does not exclude the action, resolve class membership by a verified subgroup fusion. For any strict hit, return G, H, the zero-class labels and sizes, D, and |G|. Keep unresolved fusions separate from exclusions."
  }
}
