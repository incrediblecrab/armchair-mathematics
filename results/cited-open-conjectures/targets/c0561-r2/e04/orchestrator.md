{
  "action": "deepen",
  "reason": "The certificate rules out \(n=2d+2\). At (11,4), a counterexample must use both ranks 5 and 6. Keep one block exchangeable but let the remaining coordinates behave independently: with six exchangeable coordinates, the search needs only 224 profiles and 32 probe types, and its size threshold is the actual 331.",
  "hypothesis": {
    "idea": "Search for a counterexample on 11 points invariant under permutations of a six-point block, then shrink the block to five and four points to admit successively less symmetric families. Allow every rank, not just 5 and 6.",
    "why": "For a block of size b, profile (X,t) contains all sets with marked part X and exactly t block points. Its weight is C(b,t). Two distinct profiles conflict exactly when their marked parts and block counts are comparable in the same direction. This keeps the antichain constraints exact without imposing symmetry on the marked points.",
    "compute": "Require weight at least 331 and positive occupancy in ranks 5 and 6. For each five-point probe with marked part S and q=5−|S| block points, require one missing trace (T,j), where T⊆S and 0≤j≤q. Declaring it missing forbids exactly the profiles with X∩S=T and j≤t≤b−q+j. Solve this finite model for b=6,5,4 in order. Expand any feasible solution and independently report its size, check incomparability, and give one absent trace for each of the 462 five-point probes. Treat infeasibility as an exclusion only for that block size."
  }
}
