{
  "verdict": "no hit settles it",
  "flags": [
    {"id": "10.48550/arxiv.2611.36033", "kind": "same or special case", "why": "This is the source paper: Section 5 states the equality as a conjecture, while the abstract reports bounds on the thresholds."},
    {"id": "10.5281/zenodo.24731936", "kind": "related", "why": "At payoffs (100,99,20,0), it rules out every completion of three specified opponent words above cost 1/2, but explicitly leaves the threshold equalities open for arbitrary finite machines."},
    {"id": "10.5281/zenodo.24731937", "kind": "related", "why": "This record describes the same finite tests: the profitable five-state response rules out a candidate strategy pair, not the conjectured equality."},
    {"id": "10.48550/arxiv.1008.2632", "kind": "related", "why": "Its folk theorem concerns mixed-strategy equilibrium payoffs as memory cost tends to zero, not the state cost above which only mutual defection remains."},
    {"id": "arXiv:1002.4577", "kind": "related", "why": "It studies when players can simplify their finite-automaton strategies without inducing deviations, but gives no threshold for a recurring charge per state."},
    {"id": "10.22004/ag.econ.275511", "kind": "related", "why": "It bounds strategy complexity by automaton size and studies payoffs as those size bounds grow, rather than charging players per state."},
    {"id": "10.22004/ag.econ.275510", "kind": "related", "why": "This second record reports the same asymptotic result for size-bounded automata, not an equality between state-cost thresholds."},
    {"id": "10.48550/arxiv.1912.04493", "kind": "related", "why": "It computes the memory depth of finite-state Prisoner's Dilemma strategies rather than the state costs at which those strategies cease to be equilibria."},
    {"id": "arXiv:1910.02634", "kind": "related", "why": "It constructs minimal automata for reciprocal strategies and studies cooperation under implementation error, not under a recurring state cost."},
    {"id": "10.48550/arxiv.1002.1718", "kind": "related", "why": "It approximates subgame-perfect equilibrium payoffs in discounted repeated games and considers finite-automaton implementations, but reports no state-cost threshold."},
    {"id": "10.26180/5091760", "kind": "related", "why": "It gives equilibrium conditions for turn-taking with independent randomization, not a comparison of turn-taking with all deterministic finite-machine strategies under state costs."},
    {"id": "10.48550/arxiv.2501.05481", "kind": "related", "why": "Its result forcing stage-game Nash play in every round relies on private monitoring and Blackwell equilibrium, not on automaton state costs."}
  ],
  "note": "The finite tests exclude particular strategies, but no supplied hit proves λ4 = max{λ2, λalt} for arbitrary finite machines or gives a counterexample to it."
}