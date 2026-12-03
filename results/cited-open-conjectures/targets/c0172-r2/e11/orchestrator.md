{
  "action": "deepen",
  "reason": "The sharp left shore’s 32 words are exactly the proper traces of a planar disk: its only unguarded vertex, 8, requires 0, 9 and 7 to be distinct. Delete 8 and add face 079 to the seven guarded triangles. The Four Color Theorem therefore rules out any right shore whose language contains the proper traces of a compatible planar disk.",
  "hypothesis": {
    "idea": "A marked right shore with exactly one interior core vertex may exclude all 32 left words.",
    "why": "The interior vertex can constrain distant seam positions through one neighborhood. This family also has an exhaustive description: the interior vertex and its neighbors form a wheel, with a possibly empty triangulated polygon attached outside each rim edge.",
    "compute": "Enumerate independent wheel and polygon markings by interval transfer, increasing core order until the interface tables close or the budget ends. Track seam colors, exposed neighbor-color masks and degrees capped at three; test the hub only after closing the rim. Reject shared nonseam edges. For an empty intersection, reconstruct both shores and produce a checked UNSAT certificate on the guarded graph using the unrestricted open-neighborhood clauses. Otherwise report the largest fully excluded order, or an all-orders closure certificate."
  }
}
