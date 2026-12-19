{
  "action": "deepen",
  "reason": "The cube’s vertex–face incidence graph gives 12 quadrilateral interfaces that do not all share a hub. They cannot all be rainbow: adjacent cube faces would need distinct colors, so at least two opposite face pairs would be monochromatic. Along an edge joining either such pair, both endpoints see the same three face colors and are forced to use the same fourth color, contradicting a rainbow quadrilateral. This identifies a global conflict to test, not a rainbow condition to impose.",
  "hypothesis": {
    "idea": "Independently fill the 12 quadrilaterals with small triangulated disks, or leave one unfilled as the outer face. Some choice of fillings may eliminate every way to resolve the global conflict using nonrainbow interfaces.",
    "why": "Each quadrilateral shares its four corners with different neighboring cells. A nonrainbow pattern that works for one filling must agree with the others on corner colors and jointly supply enough open-neighborhood colors at every corner.",
    "compute": "Enumerate oriented four-boundary disks through order 11. For every boundary coloring, retain the joint four corner-neighborhood masks from each assignment satisfying all interior vertices. Search over one filling per cell, allowing all boundary colorings. For each colorable selection, exclude every selection supporting the same corner colors and componentwise supersets of the witness masks; this reuses one witness without mixing records from different assignments. If a selection survives with no coloring, emit its adjacency list and plane embedding, then independently compute the exact minimum deficit with a matching lower bound and attaining assignment."
  }
}
