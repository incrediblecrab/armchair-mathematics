{
  "action": "synth",
  "reason": "The subdivision search tested paths as edge replacements. A nested quadrangle may impose a tighter constraint than a path on the color overlap of two cofacial vertices. Measuring that constraint first gives a way to select promising gadgets before assembling larger graphs.",
  "hypothesis": {
    "idea": "At k=2 or 3, individually colorable two-terminal gadgets may impose mutually incompatible overlap constraints when substituted for edges of a planar K4, five-rim wheel, or prism.",
    "why": "Scale the palette to mass 2k+1 and each vertex to mass k. For two terminals, their overlap c determines all four boundary-pattern masses: c, k−c, k−c, and 1+c. Thus each gadget exports an exact feasible interval for c. Rational colorings with matching boundary masses can be glued by refining the palette, so interval incompatibility detects fractional failure, not just failure of a (2k+1:k)-coloring.",
    "compute": "For every cofacial terminal pair in nested quadrangles with 1–6 layers, compute the exact overlap interval by rational LP over independent sets; include the 17-vertex prism near miss at k=3. Compare each interval with the bounds from shortest even and odd terminal paths, prioritizing strict tightenings. First test two gadgets in parallel for disjoint intervals; then test core substitutions using one LP on the core's vertex-membership patterns with an overlap interval per edge. Reject short odd cycles using the gadgets' parity-specific terminal distances. For any infeasible assembly, output its explicit graph, verify planarity and odd girth directly, and extract integer vertex weights with exact maximum independent-set weight A satisfying kW>(2k+1)A."
  }
}
