{
  "action": "deepen",
  "reason": "The cover census and ring tests leave a different obstruction untested: a Petersen fragment may admit several four-port colourings, yet none may satisfy four distinct neighbours simultaneously. A K5 quotient tests this without requiring the wiring to preserve a Petersen covering map.",
  "hypothesis": {
    "idea": "At each vertex of K5, take a Petersen graph and delete two vertex-disjoint edges, leaving four degree-two ports. Assign the ports bijectively to the four incident K5 edges and join the assigned ports. Test whether any resulting 50-vertex graph is uncolourable.",
    "why": "Deleting two edges retains much of the Petersen obstruction. The relative positions of the deleted edges and the port assignments can vary independently at each block. Every assembly is simple, connected, cubic and non-Petersen.",
    "compute": "Enumerate deleted-edge pairs and port bijections modulo Petersen automorphisms, allowing different block types in the same assembly. Quotient the assemblies by K5 relabellings. Compute distances by BFS in each assembled graph and solve its full colouring CNF without bounding the number of radius-3 vertices. For any UNSAT case, retain the edge list and an independently checked refutation. If all are SAT, repeat on the octahedral quotient K6 minus a perfect matching."
  }
}
