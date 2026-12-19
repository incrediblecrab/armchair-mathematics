[
  {
    "idea": "Add a multiplicity-one triple to a known quadratic example. Look for an addition that preserves the count 3 at M=1 but increases it at M=2 or 3.",
    "why": "Start with T=((4,3,2,1),(3,3),(6,4,3,2,1)), ordered as (λ,μ,ν). Its skew rows are disjoint with lengths (2,1,1,1,1), so its stretch is the paper's rectangular Kostka example with count binom(M+2,2). Adding a fixed integral hive injects the old hives into the new fiber. Thus even one extra tableau at any stretch beats both proposed formulas.",
    "compute": "Add componentwise up to two triples B=((1^p),(1^q),(2^j,1^(p+q−2j))) with 1≤p,q≤4 and 0≤j≤min(p,q). Each has coefficient one by Pieri. Deduplicate sums and count LR tableaux at M=1, pruning a branch once its count exceeds 3: further additions cannot lower it. For survivors compute exact counts at M=2 and 3.",
    "progress_signal": "A surviving triple with count at least 7 at M=2 or 11 at M=3 is a counterexample. Report the resulting partitions and the exact base and stretched counts."
  },
  {
    "idea": "Transpose connected three-row examples with coefficient 3, then stretch the transposed partitions.",
    "why": "Simultaneous transposition preserves the base coefficient but does not commute with stretching. Stretching after transposition corresponds, before transposition, to repeating every row M times rather than multiplying its length by M.",
    "compute": "Start with ((5,2),(7,4),(9,6,3)): its three LR tableaux are indexed by whether the second skew row contains 1, 2, or 3 twos. Generate further seeds with two-row inputs of width at most 7 and connected three-row outputs of width at most 10. Filter for base count 3, transpose all three partitions, then count lattice-word LR tableaux at M=2,3,4, smallest triples first.",
    "progress_signal": "Compare the counts for each transposed triple with (5,7,9) and (6,10,15), not with the original triple's branch. A value outside both predictions at the same M gives a single-stretch certificate."
  },
  {
    "idea": "Search nonrectangular Kostka fibers for three tableaux at unit scale but a stretching polynomial of degree three or higher.",
    "why": "The paper proves the rectangular case. With n letters, fixing the top row and all row sums of a Gelfand–Tsetlin pattern leaves dimension at most D=(n−1)(n−2)/2. Since LR stretching is polynomial, exact counts at M=0 through D determine the entire polynomial, making a negative result conclusive for each tested fiber.",
    "compute": "For n=4,5 enumerate nonrectangular shapes ρ with fewer than n rows and width at most 6, and positive decreasingly sorted contents a of matching size. Require strict dominance at every proper prefix to avoid forced factorizations. Count by the horizontal-strip chains of Lemma 4.9. Keep base count 3 and compute K(Mρ,Ma) through M=D, at most 6. To recover an ordinary LR triple, set R_i=sum(a_j for j≥i) and r_i=R_i−a_i: the disjoint skew rows give c^(MR)_(Mr,Mρ)=K(Mρ,Ma).",
    "progress_signal": "If neither allowed polynomial fits the exact values, choose an M where the determined polynomial differs from both and confirm it by the strip count. Report (r,ρ,R), M, and both counts. If a polynomial fits, that fiber is ruled out for every M."
  }
]
