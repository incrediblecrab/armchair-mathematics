[
  {
    "idea": "Search near the top of the finite E8 quotient with W_J of type D7. Test maximal representatives w of colength k = 2 through 8.",
    "why": "Here defect has an exact test in terms of excluded reflections. If b(v) counts reflections t with tv outside [e,w], then q_w(v) = k - b(v), since E8 has 120 reflections and ℓ(w) = 120 - k. A counterexample needs exactly k exclusions at every lookup vertex but fewer at some vertex above x.",
    "compute": "Represent the 2160 right cosets by the orbit of the fundamental weight fixed by W_J. Precompute quotient Bruhat order and maximal lifts. For each top, count b(v) over all 120 reflection labels: because w is maximal, tv ≤ w is equivalent to its coset lying below the top coset. For the lookup test, retain an upward edge only if tv itself equals the stored maximal lift. By Lemma 6.1, the positive witness z can also be sought among maximal lifts.",
    "progress_signal": "For a hit, output reduced words for x, w, z with x ≤ z ≤ w, the value b(z) < k, and the complete list of eligible upward neighbors of x, showing b = k at each and at x. A null scan rules out this colength range."
  },
  {
    "idea": "In untwisted affine G2, fix J to be the finite G2 nodes and x = w0(J). Look for a nonspherical top with positive defect away from the dominant coroot rays.",
    "why": "At this x, tx is maximal exactly when t is the minimal representative of tW_J. For an affine reflection moving the origin, that requires its image of the origin to lie on the dominant long- or short-coroot ray. A top not stable under the left finite Weyl group can distinguish these two rays from their conjugates.",
    "compute": "Enumerate w = u w0(J) for minimal representatives u of length at most 24, retaining tops missing at least one left descent in J. Build [e,w] by subwords. For every vertex, delete each position of one reduced word and evaluate the resulting product, even when the remaining word is not reduced. Counting these downward reflection edges at both endpoints gives the full degrees. Test all actual maximal upward neighbors of x and search for a positive upward neighbor off the two rays.",
    "progress_signal": "An off-ray witness z counts only if d_w(z) > ℓ(w), while d_w(x) and the degrees of every eligible neighbor equal ℓ(w). Record the words and the complete eligible-neighbor degree list; a degree increase alone is not a hit."
  },
  {
    "idea": "Test whether two right descents can jointly hide every ordinary lookup witness in affine A3. Use cyclic node numbering and J = {s1,s3}, the two opposite commuting nodes.",
    "why": "Corollary 1.4 guarantees an ordinary positive upward neighbor whenever q_w(x) = 0 and positive defect occurs above x. But one positive neighbor might retain only s1 as a right descent and another only s3. Each singleton lookup would then detect the defect while the lookup for J could miss it. This quotient is not an affine Grassmannian.",
    "compute": "Enumerate affine permutation windows through length 18. Take tops with right descent set exactly J and x ≤ w with both descents and q_w(x) = 0. From the full reflection graph on [e,w], collect all positive-defect upward neighbors y of x and tabulate Des_R(y) intersected with J. Seek both singleton masks but no mask equal to J.",
    "progress_signal": "The two singleton masks provide explicit positive witnesses; absence of the full mask proves neither they nor any other positive neighbor is eligible. Emit x, w and the two witnesses as windows, with ℓ(w) and the full degrees at x, the witnesses, and every upward neighbor retaining both descents."
  }
]
