{
  "action": "deepen",
  "reason": "At N=57, 13 roots give 78 pairs, but seven prime factors give only 64 unordered sign partitions. A collision reconstructs the modulus from bounded index gaps, without assuming that any prime factor is large.",
  "hypothesis": {
    "idea": "Exclude every normalized modulus with at most seven distinct prime factors at N=57, including even moduli.",
    "why": "Take q maximal for the primitive roots. Then q is odd or divisible by 8. Set c=1 in the odd case and c=2 otherwise. For each root pair u<v, split q/c²=PC according to which of (v−u)/c and (v+u)/c each full prime power divides. The split is unique up to swapping sides: the roots are units modulo q, and in the even case exactly one half is even. For s prime factors there are at most 2^(s−1) unordered splits. Two distinct pairs therefore share a split when s≤7.",
    "compute": "Fix the same ordering P,C for both pairs. Write their larger roots as v_i=c(k_i P+l_i C)/2; then k_i l_i is the pair's index gap, at most 56. Enumerate these positive factor pairs and the signed index difference h between the larger roots, |h|≤56. For t=P/C solve (k₁²−k₂²)t²+[2(k₁l₁−k₂l₂)−4h]t+(l₁²−l₂²)=0 exactly. Distinct root pairs cannot give the zero polynomial: identical k,l recover both endpoints. Each positive reduced rational root reconstructs P,C and q=c²PC. Test every length-57 window containing the reconstructed pairs; report 13 square indices if one wins, otherwise certify the exclusion."
  }
}
