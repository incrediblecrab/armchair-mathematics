{
  "action": "deepen",
  "reason": "A fully marked fan turns a global obstruction into an exact test on one disk: can a boundary path use only three colors, with consecutive colors distinct, while every vertex off the path is satisfied? This tests arbitrary disk interiors without repeating the square-grid search.",
  "hypothesis": {
    "idea": "Find a triangulated disk D and a proper subpath P = p₀…pₖ of its simple outer cycle for which that test has zero solutions. Glue a fresh vertex w outside D to every pᵢ, then insert a fresh degree-three vertex into each new triangle wpᵢpᵢ₊₁, adjacent to its three corners.",
    "why": "Each inserted vertex forces w,pᵢ,pᵢ₊₁ to have distinct colors. Thus P must avoid the color of w and be proper along its edges. Conversely, any disk assignment meeting the test extends: give w the excluded color and each inserted vertex its triangle's missing fourth color. Every fan vertex, including every pᵢ, then sees three colors in a K₄. Vertices off P have unchanged open neighborhoods. The disk test is therefore necessary and sufficient, not merely a precoloring filter.",
    "compute": "Enumerate nonisomorphic disk cores and boundary subpaths up to symmetry, prioritizing paths with at least four vertices and at least two consecutive outer vertices off the path. Include partially face-marked cores, but recompute degrees after marking. Fix w's color to 3; range over all proper path words on {0,1,2} and all four-color assignments off P, enforcing the paper's threshold only off P. For any zero, output the assembled facial walks, verify simplicity and triangular bounded faces, and independently certify unsatisfiability on the full graph's open neighborhoods."
  }
}
