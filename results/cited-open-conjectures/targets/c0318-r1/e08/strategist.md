[
  {
    "idea": "Test whether three root-triangle classes in the 12-gon can beat 4862 when two classes are optimized jointly and the third contains every completion of a prescribed dissection.",
    "why": "Root at side (0,11). Apex 1 gives ear star A at (1,11); apex 10 gives ear star B at (0,10). An interior apex gives a third class outside both stars. Unlike a two-of-three chord rule, this construction lets members of A and B meet on any chord.",
    "compute": "For k=2,3,4,5, start with P={(0,k),(k,11)} and test P alone and with one additional compatible chord of length 2 or 3. Let X be all triangulations containing P. Keep the members A' of A and B' of B that meet every member of X. Build the bipartite graph of chord-disjoint pairs between A' and B'. For fixed X the exact optimum containing X in these three parts is |X|+|A'|+|B'|−ν, where ν is the maximum matching size. Recover the selected masks by taking the complement of a minimum vertex cover.",
    "progress_signal": "4863 or more gives an explicit witness after pairwise mask verification. Otherwise, a matching and equal-size vertex cover certify the exact deficit for each P, not just a failed attempt to extend X."
  },
  {
    "idea": "Look for a 12-gon family that takes more orientations of a particular triangulation shape than an ear star does, without imposing rotation invariance.",
    "why": "Partition the masks into rotation orbits O and put q(O)=|O∩S| for one fixed ear star S. Since the q(O) sum to 4862, every counterexample must contain a pairwise-intersecting seed of q(O)+1 masks from some single orbit. This is a necessary condition even for a completely asymmetric counterexample.",
    "compute": "Each orbit has at most 12 masks. Enumerate its intersecting seeds of size q(O)+1 up to dihedral symmetry, and tabulate the maximum intersecting subset size α(U) for every subset U of each orbit. For a seed, form L, the masks meeting every seed member. Discard it if the sum over orbits of α(L∩O) is at most 4862. On surviving seeds, branch on individual mask inclusion, updating L and the same table bound; retain explicit intersecting incumbents.",
    "progress_signal": "Report which shapes and orientation subsets survive the exact bound. Eliminating every seed would settle n=12; a surviving seed is only a search lead, whereas an incumbent of 4863 verified masks is a counterexample."
  },
  {
    "idea": "Test asymmetric weighted thresholds on length-2 and length-3 chords at n=16,20,24, where exact counting does not require listing triangulations.",
    "why": "Three consecutive length-3 chords are pairwise crossing, so even two triangulations together cannot use all three. Such constraints can force two high-scoring triangulations to share a chord at a lower threshold than half the total weight. An asymmetric weight boost avoids the obstruction that a triangulation and its one-step rotation are chord-disjoint and have equal score under uniform cyclic weights.",
    "compute": "Give (i,i+2) weights (2,0,1,0) by i modulo 4, give (i,i+3) weights from each cyclic shift of (1,1,1,0), and boost (0,2) by h=1,…,8. Compute M=max min(w(R),w(B)) over disjoint red and blue chord sets, each internally noncrossing. Use a cyclic scan assigning each short chord red, blue, or unused; only spans of at most three need crossing checks, including at the wrap. Then F={T:w(T)>M} is intersecting. Count F exactly by the root-triangle Catalan recurrence with a score-generating polynomial, charging each new diagonal once.",
    "progress_signal": "Record n, weights, M, and the exact coefficient sum above M. A sum greater than C_{n−3} certifies the explicitly defined family without expanding it; equality or a smaller sum is not a counterexample."
  }
]
