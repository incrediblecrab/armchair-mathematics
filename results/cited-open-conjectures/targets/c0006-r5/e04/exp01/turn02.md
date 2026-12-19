REPORT:
**No 28-vertex avoider has exactly six red path ranks.** The symbolic search excluded all 21 ordered rank-size profiles: all six placements of a single size-3 rank and all fifteen placements of two size-4 ranks. It covered all interleavings consistent with avoidance and used the blue path orientation \(1,6,2,5,3,4\). Every UNSAT result was independently checked by reverse unit propagation.

All 15 profiles with a size-5 final rank were contradictory by unit propagation alone. For the remaining six, 52 candidate colourings yielded 1,944 added constraints from witnessed blue alternating paths before all six profiles were excluded.

Five or fewer ranks cover at most 25 vertices without a blue \(K_6\), since each rank is a blue clique. Thus **any 28-vertex avoider must contain an increasing red path on at least seven vertices**. This rules out the six-rank hypothesis, but does not settle Conjecture 4.13 at \((6,6)\).
