{
  "action": "deepen",
  "reason": "The bipyramid bound excludes oblique axes whose projections of both poles lie in the equatorial triangle. Test the complementary regime with a cover whose cost can be computed exactly, including overlap in the oblique base.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Take a triangular bipyramid with equator Q and oblique direction (v,1). In each horizontal slice, remove strips along the three sides, leaving a translated homothet T_t of Q. Allow whole slices to be covered by one side strip. Choose v so that at least one pole projects outside Q along (v,1).",
    "why": "On a height interval where the translation and scale of T_t are affine, the footprint swept out by T_t−tv is exactly the convex hull of its two endpoint triangles. The oblique cylinder pays for the union of these polygons, not their sum or their convex hull. This tests whether reusing a footprint above and below the equator offsets the side-strip cost.",
    "compute": "Search rational equators, poles, slopes and piecewise-affine residual triangles, with a breakpoint at the equator. Integrate the side-strip widths and add the exact polygon-union area divided by sqrt(1+‖v‖²). Compute the minimum shadow by evaluating the facet projection formula in directions normal to pairs of nonparallel facet normals. Retain only a strict physical gap with explicit slice endpoints, so coverage and both area bounds can be checked in Lean."
  }
}
