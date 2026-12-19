{
  "action": "deepen",
  "reason": "Search all 12-point masks of the 24 projective F₄ rays. Unlike the quartic configurations, these masks can have three-point lines: such a line lowers the projection count by two and needs no parallel mate. There is an exact chart filter that exploits this distinction.",
  "hypothesis": {
    "idea": "Some 12-point subset of the rays [eᵢ], [eᵢ±eⱼ] for i<j, and [(1,±1,±1,±1)] admits an all-even affine chart.",
    "why": "For a chart with infinity plane H, group the mask’s projective secant lines by their intersection x with H. The loss 12−n(x) is the sum of |L∩S|−1 over that group. Thus only lines containing an even number of sites need pairing, and two such lines can pair only if their intersection is an unselected point of H.",
    "compute": "Reduce masks by symmetry. Branch on partners for the even-occupancy lines, rejecting skew pairs and any span of required intersections that contains a selected site or exceeds a plane. Three noncollinear intersections fix H. If only a point or line is forced, retain the whole chart family: for each secant PQ its infinity point is h(P)Q−h(Q)P, where H=ker h. Stratify by coincidences and collinearities of these points using exact minors. For every surviving chart type test all n(d) and m(d×e); report a counterexample only with explicit affine coordinates and the complete projection-count certificate."
  }
}
