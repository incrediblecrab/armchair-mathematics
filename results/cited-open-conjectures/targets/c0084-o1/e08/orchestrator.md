{
  "action": "deepen",
  "reason": "Test ordinary affine G₂ at corank eight for all top lengths. At corank seven, 25 zero-defect starts had no positive cover but were detected three ranks up. Corank eight is the first depth where a neighbor five ranks up can have positive defect.",
  "hypothesis": {
    "idea": "A corank-eight zero start below a regular corank-seven cover may lose every positive detector while retaining a positive point above it.",
    "why": "The 1,376 previously found starts are not an exhaustive seed list. On a saturated chain from a regular corank-seven point to a positive point, the first cover is either positive or regular with a positive point above it. The previous search handled the second case; adding regular lower covers of all positive corank-six points handles the first.",
    "compute": "Union and deduplicate those two seed sets, refine the symbolic regions to depth eight, and enumerate their lower covers x. For each x, compute its full upward reflection star against every interval vertex at coranks 7, 5, 3 and 1, not just vertices above the seed. A witness needs exactly eight upward neighbors, all of defect zero. If found, give explicit words for x,w and a positive z, with exact star counts certifying every defect. Cross-check the symbolic enumeration against direct enumeration through top length 40 before claiming an all-length exclusion."
  }
}
