{
  "action": "deepen",
  "reason": "Search bounded width rather than bounded rank. Width four allows target triples of arbitrarily large rank, yet conjugation reduces the base count to a hive with only three interior coordinates. This makes an exact search without a partition-size cutoff plausible.",
  "hypothesis": {
    "idea": "Some triple (α′,β′,γ′), where α, β, γ each have at most four parts and prime denotes conjugation, has exactly three base tableaux but at least seven tableaux at scale two.",
    "why": "Let Dα repeat each part of α twice. Since (2α′)′=Dα, simultaneous conjugation identifies the target’s doubled coefficient with c(Dα,Dβ;Dγ), an ordinary coefficient of rank at most eight. This does not assume conjugation commutes with stretching. Seven distinct doubled hives suffice to contradict both predictions.",
    "compute": "Allocate 30 runs. For j=3,4, project the integer rank-four hive inequalities for j lexicographically ordered distinct hives sharing one boundary onto (α,β,γ). Take the exact Presburger set difference S₃ minus S₄; it describes precisely the base-count-three boundaries. On each resulting piece, test integer feasibility of seven ordered rank-eight hives with boundary (Dα,Dβ,Dγ), eliminating coordinates forced by repeated parts. For a witness, output the conjugated partitions and independently enumerate their three base tableaux and exact doubled count. If all pieces are infeasible, record only the resulting exclusion: no width-at-most-four failure at M=2."
  }
}
