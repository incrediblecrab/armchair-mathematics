{
  "action": "synth",
  "reason": "A joint obstruction can disappear in every two-hole projection. The order-eight bound and the observed rim correlations suggest searching for several holes around one connected uncovered component, choosing their locations as well as their parities.",
  "hypothesis": {
    "idea": "An asymmetric disk with a connected uncovered set U of 8–12 vertices meeting the outer boundary admits a placement of guarded paths for which no coloring of U and the rims extends.",
    "why": "Fixing U lets the search vary many holes without changing any neighborhood tested on U. A single valid coloring can then rule out every placement, orientation, and parity combination that it satisfies.",
    "compute": "Choose disks where every vertex outside U belongs to a bounded triangle disjoint from U. Among those triangles, select face-disjoint adjacent pairs with simple quadrilateral rims. Fill each selected quadrilateral with a guarded path of length 2 or 3 in either orientation; guard every unpaired eligible triangle. For each proposed design, solve exactly on the original vertices: test the paper's thresholds on U, require rainbow corners on unpaired guards, and test each selected rim against its oriented E or O relation. For each witness, exclude all designs it satisfies, not just the current design. If a design has no witness, expand it to an explicit plane graph, list its faces, and independently certify UNSAT for unrestricted four-color maps using only the final open neighborhoods."
  }
}
