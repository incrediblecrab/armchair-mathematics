{
  "action": "deepen",
  "reason": "At composite orders, a family contained in two translate stars could still beat one star. A bipartite matching test settles this exactly: a failed matching produces an explicit surplus family, not merely a failed upper bound.",
  "hypothesis": {
    "idea": "Search for a Hall obstruction between two translates at n=35, starting with the 27 unflagged four-point patterns. Write A=C, E=C+t, K=A∩E, X=A∖E, Y=E∖A, and d=|X|=|Y|>0. Join nonempty P⊆X to nonempty Q⊆Y when no translate of C contains K∪P∪Q.",
    "why": "A perfect matching pairs every P∪I with its matched Q∪(K∖I), for every I⊆K. Each pair is incompatible, giving the star bound. Conversely, if L is Hall-deficient, select the empty exterior, all P∈L, and all nonempty Q outside N(L). Adjoin every subset of K to each selected exterior. These holes are pairwise compatible and number exactly 2^|K|(2^d+|L|−|N(L)|)>2^|C|.",
    "compute": "Screen each distinct translate pair by levels. For 1≤k<d, count distinct translates F with K⊆F⊆A∪E and |F∩X|=k. Each forbids just one matching edge between levels k and d−k. If every count is below binom(d,k), each level retains a perfect matching; pair X with Y to finish and skip that case. For survivors, run the full bipartite matching test, grouping identical witness masks by capacity. Expand any Hall obstruction and record a covering shift for every pair of maximal holes. If the four-point cases pass, apply the same screen across the remaining n=35 classes."
  }
}
