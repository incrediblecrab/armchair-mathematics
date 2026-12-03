{
  "action": "deepen",
  "reason": "Frame F gives a reproducible control without the missing seed. A cap with pole diagonal ab and both triangles guarded admits exactly C and D: both poles must differ, and each path endpoint must avoid both pole colors. Intersecting {C,D}² with F's recorded support AD, BB, BD, CC, DA, DB leaves only CC. Thus BB is unavoidable for parity caps, not for caps in general.",
  "hypothesis": {
    "idea": "Two asymmetric triangulated quadrilateral caps can be incompatible on F, either because their rim words conflict or because neither supplies a color needed at a shared rim vertex.",
    "why": "The holes share edge 17. A cap can admit a rim word without satisfying every rim vertex internally, so word compatibility alone can overestimate which cap pairs extend.",
    "compute": "First reproduce the guarded-diagonal CC control on F with stars 2,5,6. Then enumerate simple triangulated quadrilateral disks through order 10 in all rim orientations. For each coloring satisfying every interior vertex, retain the labeled rim word and the four sets of colors seen at the rim. Deduplicate these signatures and join cap pairs to F, including non-adjacent-distinct rim words. At shared vertices take the union of all neighbor-color sets and test the degree in the glued graph. For any empty join, publish the facial walks, verify simplicity and triangular bounded faces, and independently count unrestricted valid maps on the final graph."
  }
}
