[
  {
    "idea": "Two exceptional vertices on the same bipartition side have complementary color defects.",
    "why": "It suffices to test weight exactly 6t+2: coloring an additional empty vertex preserves feasibility. Let A={u_even,v_odd} and B=V\\A. If the empty set is A\\{p,q}, each color occurs twice across N(p) and N(q), counting multiplicity: its count is congruent to 2 modulo 3 by degree counting, and the three counts sum to 6. Since both neighborhoods cannot already be rainbow, their color multisets must be (a,a,b) and (c,c,b).",
    "compute": "For t=3,9,15 (sufficient collectively by the reduction below), enumerate hole pairs up to rotation. Form the binary adjacency matrix H with rows A and columns B. Encode colors as 01,10,11: three nonzero labels are rainbow exactly when their XOR is zero. Delete rows p,q and find two binary kernel vectors whose supports cover B. If H is invertible, just test whether columns p,q of H inverse cover B.",
    "progress_signal": "A covering pair gives the two color bits at every vertex of B; color p,q arbitrarily. For any positive result in these searches, output t and both indexed label strings, count their nonzeros, and verify that the neighbor labels at every zero are exactly {1,2,3}."
  },
  {
    "idea": "A single empty vertex switches to the opposite bipartition side, freeing three neighboring vertices from their rainbow constraints.",
    "why": "If y is the only empty vertex in B, all three vertices of N(y) must be colored. At weight 6t+2 these are exactly the colored vertices in A. Thus the entire support is forced by y, unlike the two-hole hypothesis.",
    "compute": "At each of t=3,9,15 test an outer center and an inner center; rotations cover all placements and exchange the bipartition sides. Set U=(A\\N(y))∪{y}. On V\\U build a graph by making N(z) a triangle for each z in U. Fix the three colors on N(y) to break color symmetry and decide ordinary 3-colorability exactly.",
    "progress_signal": "A proper 3-coloring directly supplies the witness. Six certified non-3-colorability results exclude this mechanism on all three base graphs."
  },
  {
    "idea": "A larger exchange leaves at least two empty vertices on each bipartition side. Test whether such a region can close across the graph's one-row twist.",
    "why": "A first counterexample cannot require arbitrarily large t. Every spoke has a colored end, so at weight 6t+2 at most two blocks contain a doubly colored spoke. In consecutive blocks without one, the empty outer row sets are disjoint and each has size at least three, since empty inner vertices are independent on a 6-cycle. Thus the row sets alternate. The three colored inner vertices have distinct colors, and each colored outer vertex takes the color of the opposite inner vertex. The color on the unique colored end of spoke r therefore depends only on r modulo 3. At each row residue, three successive such blocks must show all three colors by the middle block's empty outer constraint. Hence colors repeat after three blocks and full labels after six.",
    "compute": "For t≥21 there are at least eight consecutive blocks without a doubly colored spoke. Rotate the seam outside that run and number its first eight blocks 0 through 7. Blocks 0,1 equal blocks 6,7 respectively, so deleting blocks 1 through 6 preserves both boundary neighborhoods and the twist. This reduces t by 6 and weight by 36. Iterate to t=3,9,15. On those three graphs run exact SAT with labels 0,1,2,3, exactly 6t+2 nonzeros, at least two zeros on each side, and a clause for each vertex and color requiring that color in its neighborhood if the vertex is zero.",
    "progress_signal": "A verified model refutes the bound. Checked exclusions for all three support classes on the base graphs, together with the shortening argument, prove it for every admissible t. The paper's reported base optima 22, 60, and 96 favor that outcome."
  }
]
