{
  "action": "deepen",
  "reason": "The E₆ near-miss loses seven of eight positive neighbors to the parabolic filter. Rather than modify its top one cover at a time, test every E₆ top and bottom for every J with |J|≥3. The largest such quotient has only 6,480 vertices.",
  "hypothesis": {
    "idea": "An E₆ top incomparable with the known near-miss top may retain a positive witness but lose the sole eligible detector. An exhaustive quotient search also includes nonfixed bottoms missed by folding.",
    "why": "Use a dominant weight λ with stabilizer W_J. At uλ exactly ℓ(w_J) reflections fix the weight; every other reflection has a distinct image, since the weight difference determines its root line. Thus q_w(u) is the degree in the full orbit graph induced by the quotient lower interval minus (ℓ(w)−ℓ(w_J)). This computes defect without assuming that a reflection carries maximal representatives to maximal representatives.",
    "compute": "For each J and maximal top w, mark all positive orbit vertices and propagate marks down quotient Bruhat covers. At each marked zero bottom x, inspect every incident reflection t, including noncovers. A positive image counts as a detector only if tx>x and tx itself is maximal, not merely its coset lift. For any failure, recover a marked positive witness z and independently recount all 36 E₆ reflections at x, z, and every eligible neighbor. Otherwise report the number of zero bottoms requiring detection and the number with exactly one detector."
  }
}
