{
  "action": "deepen",
  "reason": "At p=29, chords to two fixed fibers ruled out every reported survivor. Test p=31 next: the same constraint is exact even when a ray has slack and Vosper’s theorem no longer forces arithmetic progressions.",
  "hypothesis": {
    "idea": "No p=31 profile with a direction budget of at most 31 admits all its ray slices over one common largest-line height set A.",
    "why": "On each ray, normalize a marked fiber B to quotient coordinate 1. Its chords to A force B−A into the ray’s slope set C. A cap k leaves only k−|B−A| extra slopes to choose, and each choice constrains every remaining fiber simultaneously.",
    "compute": "Independently regenerate the p=29 control (56 profiles, 61 assignments), then run at p=31. For each common normalized A, enumerate marked B and k-element supersets C of B−A. At each t≠0,1 retain heights in I_t = (⋂_{a∈A}(a+tC)) ∩ (⋂_{b∈B}(b+(t−1)C)). Assign the required fiber sizes to distinct t, checking chords between those fibers against C as well. Record a rejection witness for each discarded assignment; for survivors, enumerate compatible quotient supports and lifts. Count a counterexample only with 31 explicit points, a nonzero affine-frame determinant, and at most 31 distinct normalized pair differences."
  }
}
