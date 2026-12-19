{
  "action": "deepen",
  "reason": "The 56 affine A₃ starts with no detecting cover are the strongest lead: a failure there requires losing only the longer detectors. The 96 outside-slice-only edges do not tell us how many such detectors any one start has.",
  "hypothesis": {
    "idea": "A nearby larger top can turn the last long detector into a zero-defect vertex while leaving the start at zero and a positive witness above it.",
    "why": "For an extension w′ ≥ w of length gain k, let g(v) count reflections t with tv in I_w′ but not I_w. At every old vertex, q_w′(v) = q_w(v) + g(v) − k. Thus x stays at zero exactly when g(x) = k, while a defect-one detector becomes zero exactly when g(y) = k − 1.",
    "compute": "For each of the 56 starts, count distinct eligible positive endpoints and mark whether the start supports an outside-slice-only edge. Record the shortest noncover-only pair with every eligible left label, length gain and degree. Prioritize seeds with the fewest detectors; enumerate tops w′ ≥ w in M_{1,3} of length 19–22 with length gain at most four, using Bruhat rather than weak order. At each surviving zero start, check every eligible endpoint, including new ones, and search the full [x,w′] for a positive witness. Certify any failure with explicit windows and exact full-interval degrees."
  }
}
