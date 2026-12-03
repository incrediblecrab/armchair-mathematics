{
  "action": "deepen",
  "reason": "The cheapest new test for q=27 is at modulus 9: an unmarked witness of length 44 scales to 132, and the completing triple supplies the last three terms. The previous search tested 42 and 45, so it did not settle this criterion.",
  "hypothesis": {
    "idea": "Every rank-five second basis modulo 9 admits unmarked counts of length 44 or 45. If true, this excludes the entire two-atom-plus-triple family at q=27 for every lift and every completing triple.",
    "why": "Tripling each count preserves the zero sum modulo 27 for every lift and uses at most 24 of the 26 available copies per column. A length-45 witness therefore reaches 135 directly; a length-44 witness reaches 135 with the triple.",
    "compute": "Normalize the first basis to I. Discard mod-3 bases with an unmarked length-15 witness, but retain those known only to attain 14. For each remaining F₀ up to row and column permutations, write t=3v+u with u,v in {0,1,2}⁵. For a lift F, write [−Fu]₉=d+3b in ternary digits. The attainable lengths for this u are exactly |u|+|d|+3(|v|+|[b−F₀v]₃|), where bars denote coordinate sums. Cache the v-length sets by (F₀,b); test one-column u first, then column pairs, then all u for survivors. Only lifts missing both 44 and 45 need testing at q=27. For those, test core lengths 127, 130, 132 and 135; report a counterexample only for an explicit basis and triple with exact indexed coefficient N₁₃₅=0."
  }
}
