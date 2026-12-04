import PDStateCost.Statement
import PDStateCost.Basic
import PDStateCost.Positional
import PDStateCost.Walks
import PDStateCost.Equilibrium
import PDStateCost.Endgame
import PDStateCost.Main
import PDStateCost.Audit

/-!
# The upper bound λ₄ ≤ max{λ₂, λ_alt} for the repeated Prisoner's Dilemma with state costs
(arXiv:2611.36033v1)

Root module. `PDStateCost/Statement.lean` states, from the paper's definitions (Moore machines,
the joint run, πᵢ as the average over the eventual joint cycle, Uᵢ = πᵢ − λ|Mᵢ|, Definition 1),
`UpperBound`: in the regular regime (T > R > P > S, 2R > T + S, 2P ≤ R + S), for every per-state
cost λ > max{λ₂, λ_alt}, every Nash equilibrium yields the payoff profile (P, P); and `Lam4Bound`:
λ₄ = sup{λ ≥ 0 : an NE yields v ≠ (P, P)} ≤ max{λ₂, λ_alt}. Here λ₂ is the value
max_N g(N) given by the paper's Proposition 4 and λ_alt = min{(T − R)/2, (T + S)/2 − P}.

`Basic` handles averages over the eventual cycle and the player swap; `Positional` builds lasso
responses that follow a simple cycle of the opponent's state graph; `Walks` decomposes closed walks
and proves Lemma 1; `Equilibrium` derives equal sizes, the all-D floor, the merge lemma and
complementing recurrent play; `Endgame` reduces to strict alternation and rules it out; `Main`
proves `upper_bound` and `lam4_bound`. `Audit` fails the build if a main theorem depends on
`sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
