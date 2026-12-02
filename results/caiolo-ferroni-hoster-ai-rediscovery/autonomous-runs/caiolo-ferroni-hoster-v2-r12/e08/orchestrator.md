{
  "action": "deepen",
  "reason": "The paving tests varied block sizes but imposed every rank cap at the same rank. Compatible caps at different ranks give a new search direction: their corrections to Q add exactly, so we can test many realizable combinations without enumerating their flats.",
  "hypothesis": {
    "idea": "Look for a root collision in a split matroid whose bases are the r-subsets X satisfying |X∩B_i|≤a_i. Use blocks of distinct caps with 0<a_i<min(r,|B_i|), n−|B_i|>r−a_i, and |B_i∩B_j|≤a_i+a_j−r.",
    "why": "Along a permutation's chain of prefixes, any block that lowers a prefix rank below the uniform rank must also violate its cap at the length-r prefix. Compatibility prevents two blocks from doing that. Thus the permutation rank-sequence histogram is the uniform histogram plus the sum of the individual block corrections. Flag counts, and hence Q, are linear in this histogram. The corrections depend only on block size and cap; the intersections matter only for realizability.",
    "compute": "For r=7,9,11 and r+3≤n≤4r, precompute each one-block Q from the rank-r truncation of U_{a,|B|} plus n−|B| coloops in direct sum. Exhaust all distinct-cap pairs: sizes s,t and caps a,b are realizable exactly when max(0,s+t−n)≤a+b−r, by placing the blocks at opposite ends of [n]. Then extend the closest-root cases with further explicitly compatible blocks. Screen via Q=Q_uniform+Σ(Q_i−Q_uniform). For any suspect, publish the actual blocks, recompute H* by incidence inversion on their flats, and use exact Sturm counts on its square-free part."
  }
}
