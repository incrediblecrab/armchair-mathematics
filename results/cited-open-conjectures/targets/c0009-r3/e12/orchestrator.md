{
  "action": "swarm",
  "reason": "The (4,9) proof settles that pair. The best new construction test is at (7,5): swapping consecutive vertices joined by a red edge preserves blue-cycle avoidance but can destroy a red alternating path. The earlier occupancy search did not exhaust these orders. Run this alongside the near-witness search at (9,4) and the proof transfer to (4,10).",
  "hypothesis": {
    "idea": "A reordered blow-up of the 14-site cycle square may give an avoiding coloring on 27 vertices, exactly the (7,5) threshold.",
    "why": "Color pairs red at cyclic site distance at most two and blue otherwise. In site order, a blue pentagon would require five clockwise advances of at least three sites, exceeding 14. A consecutive red-pair swap preserves this obstruction: a selected set containing both swapped vertices cannot have a blue perimeter in either order, and every other set retains its cyclic order.",
    "compute": "At (7,5), start with two vertices per site except one singleton. Fix the relative order of every blue pair to its site order and search the linear extensions, allowing every final cyclic cut. Whenever a red traversal is found, block the relative order of just its seven vertices. Then vary occupancies summing to 27 with every consecutive triple totaling at most six. Independently search (9,4) on K28 using the degree-15 regular versus degree-16 split, and (4,10) on K28 using a blue closing edge plus an increasing path of exactly nine edges, split 4+5. For any candidate, output the explicit order and coloring and independently count both red traversals and blue perimeters on all target-sized subsets."
  }
}
