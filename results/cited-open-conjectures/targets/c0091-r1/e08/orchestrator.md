{
  "action": "synth",
  "reason": "The width-five fixed point covers linear growth. Joining two independently built fragments while leaving ports for a third branch tests a larger family. The existing inclusion pruning still works: shrinking either child's four-colour table can only shrink the joined table.",
  "hypothesis": {
    "idea": "A branched width-five construction admits an unrestricted colouring but no four-colouring. Test the (5,5,4) junction first: join two five-port fragments along three edges, then close the four remaining ports against a third fragment.",
    "why": "Each pair of branches might be compatible in isolation while no single four-colour assignment satisfies all three interfaces. Repeated branching also reaches fragments beyond the cap census without increasing the port bound.",
    "compute": "Start from a single vertex with three ports. Join disjoint connected fragments along every nonempty port matching that leaves at most five ports and creates no parallel edge. Match both endpoint colours in reverse on glued ports, then project to surviving ports; for unrestricted witnesses, enumerate all consistent relative palette identifications. Keep inclusion-minimal four-tables per ordered endpoint partition and witness pattern, with reconstruction pointers. Iterate to a fixed point or a witness-bearing closure with an empty four-table. For a hit, output the adjacency list, witness colouring and independent exhaustive four-colour branching counts. A negative fixed point excludes only this binary construction family."
  }
}
