import PDStateCost.Statement
import PDStateCost.Basic
import PDStateCost.Positional
import PDStateCost.Walks
import PDStateCost.Equilibrium
import PDStateCost.Endgame
import PDStateCost.Main
import PDStateCost.Equilibria
import PDStateCost.Conjecture
import PDStateCost.Audit

/-!
# λ₄ = max{λ₂, λ_alt} for the repeated Prisoner's Dilemma with state costs (arXiv:2611.36033v1)

Root module. `PDStateCost/Statement.lean` states, from the paper's definitions (Moore machines,
the joint run, πᵢ as the average over the eventual joint cycle, Uᵢ = πᵢ − λ|Mᵢ|, Definition 1),
`Conjecture`: in the regular regime (T > R > P > S, 2R > T + S, 2P ≤ R + S),
λ₄ = sup{λ ≥ 0 : an NE yields v ≠ (P, P)} equals max{λ₂, λ_alt}, where
λ₂ = sup{λ ≥ 0 : an NE yields (R, R)} and λ_alt = min{(T − R)/2, (T + S)/2 − P}. It also states
`UpperBound` (above max{max_N g(N), λ_alt} every NE yields (P, P)) and `Lam4Bound`.

`Basic` handles averages over the eventual cycle and the player swap; `Positional` builds lasso
responses that follow a simple cycle of the opponent's state graph; `Walks` decomposes closed walks
and proves Lemma 1; `Equilibrium` derives equal sizes, the all-D floor, the merge lemma and
complementing recurrent play; `Endgame` reduces to strict alternation and rules it out; `Main`
proves `upper_bound` and `lam4_bound`. `Equilibria` proves a potential bound and the explicit
equilibria of Propositions 7 (the alternator) and 4 (the password machines); `Conjecture` proves
Proposition 4 (`prop4 : lam2sup G = lam2 G`) and `conjecture : Conjecture`. `Audit` fails the
build if a main theorem depends on `sorryAx` or on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.
-/
