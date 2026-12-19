{
  "action": "deepen",
  "reason": "The evidence through order 24 favours an affirmative answer. The order-22 split-claw obstruction gives a targeted final test: it is a K4 with three rim edges replaced by inequality gadgets. Vary all edge gadgets together to see whether unrestricted feasibility can return before four-colour feasibility does.",
  "hypothesis": {
    "idea": "A small cubic core with independently decorated edges may require five colours even though no single two-port gadget forces the palette gap.",
    "why": "The split claw shows that constraints from three decorated edges can jointly rule out every colouring. The two-port closure results do not settle simultaneous decorations on every edge of K4, K3,3 or the triangular prism.",
    "compute": "Start with K4, then K3,3 and the prism. Give each edge either the bare relation 0110 or an oriented nonempty seed relation from the catalogue. Use x_v for the core colour and y_ve for the neighbour colour seen along edge e=uv. Test the edge mask on (y_ue,y_ve,x_u,x_v); at each v require all three y_ve to differ from x_v and to use exactly two colours. Each four-colour witness rules out every decoration admitting its bit on every edge. For remaining decorations test unrestricted equality partitions with the unrestricted masks. For any separation, expand the stored seeds, give the adjacency list and explicit upper colouring, and certify four-colour unsatisfiability directly on the expanded graph."
  }
}
