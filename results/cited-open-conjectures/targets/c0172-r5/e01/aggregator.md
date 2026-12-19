[
  {
    "idea": "Search the width-4-to-6 outer collars on a guarded parity strip. Fix the strip parameter at h=1 without loss.",
    "why": "The strip has exactly three boundary color patterns up to renaming: the boundary 4-cycle is properly colored, and either opposite pair, or both, can be equal. Distinct pole colors force the even path to alternate the other two colors; equal poles permit any two endpoint colors avoiding the pole color. This relation is independent of h.",
    "compute": "Initialize with those three patterns and all four boundary vertices satisfied: giving each degree-three guard its triangle's missing color witnesses this. For each permitted exterior attachment, try all four new colors, update open-neighbor masks and degrees capped at three, and test vertices as they leave the boundary. Keep each word's reachable table separate.",
    "progress_signal": "Find a single collar word whose final boundary test rejects all three patterns. Killing only one opposite-pair equality is not enough. A fixed point of whole tables instead excludes every collar word."
  },
  {
    "idea": "Search guarded L/R annuli using the 144-state transfer before trying wider annuli.",
    "why": "Two guarded diagonals ending at one rim vertex can force it to the hub color. Two such forced vertices flanking a degree-three rim vertex contradict its neighborhood condition. The remaining question is whether every inner-cycle coloring encounters a conflict.",
    "compute": "Fix the hub at 0. A column (A_i,B_i) has 12 choices because A_i is nonzero. Transfer on consecutive column pairs, requiring consecutive inner colors to differ. At a guarded rim vertex require its color outside every incident guarded inner pair; otherwise test its actual rim and inner neighbors for three colors. These tests are exact: hub-face centers can take the third nonzero color and guards the missing fourth color.",
    "progress_signal": "For a sector word w and repetition m with m|w|≥4, an all-zero Boolean diagonal of P_w^m excludes every inner and outer coloring simultaneously."
  },
  {
    "idea": "Use one edge-interface search for pentagonal wheel trees with ears and for double-fan chord trees on an octahedral core.",
    "why": "An ear forces its attachment endpoints to differ, while an isolated pentagonal wheel needs monochromatic rim edges. The interface is small enough to test whether the ear's extra neighbor repairs that conflict instead of preserving it.",
    "compute": "Record both endpoint colors and both open-neighbor masks, including the opposite endpoint; collapse masks of size at least three to FULL. There are only 27 row types up to simultaneous color renaming. Match labeled representatives at joins, union masks, and check each forgotten vertex. Check a leaf ear at degree two. For a double fan, fix pole colors and scan successive path-color pairs, retaining the mask seen by the poles.",
    "progress_signal": "Close the attainable whole branch tables separately under each family's operations, saving one realizing tree per table. A rejecting five-slot wheel or six-vertex octahedral root gives an explicit tree; pooling rows from different trees would not."
  },
  {
    "idea": "Merge the short periodic list collars and selectively stellated rings of fans: after shifting the b indices they use the same sectors.",
    "why": "A marked bridge triangle restricts its outer corner to two colors. A bare two-edge outer fan forces its endpoints to differ. A three-edge fan does not force endpoint equality under the paper's nonproper coloring definition.",
    "compute": "Use the proposed circumferences and marking choices, with fan path length two or three. Eliminate each insertion by requiring rainbow corners and assigning the missing color; all touched corners are then satisfied. Fix the hub color. Transfer on the 256 color tuples (a_prev,z_prev,a_i,b_i), where z_prev is the preceding fan's last internal vertex. Consecutive sectors determine the full neighborhoods of the departing vertices. A marked hub face already satisfies the hub.",
    "progress_signal": "An all-zero diagonal of the powered cyclic word product is an exact certificate. Start with one exceptional fan length, but retain equal colors on adjacent vertices unless a neighborhood test forbids them."
  },
  {
    "idea": "Test the two-layer list collar separately: unlike the short fan collar, it induces a genuine list-coloring obstruction on an outer cycle.",
    "why": "The degree-three vertices s_i and x_i force consecutive b colors to differ and exclude the colors of a_{i-1}, q_i and a_i from b_i. On an odd cycle, one common two-color list is impossible. A single cap coloring inducing that list does not rule out other cap colorings.",
    "compute": "Fix the hub color and transfer on the colors and incoming neighbor masks at (u_{2i-1},q_i,b_i). Enumerate the sector's diagonal and face-mark choices as letters, not as choices available to the colorer. For each fixed letter test internal and departing vertices. Label transitions by the local hub-neighbor mask, unioning masks along a walk but keeping alternative walks separate.",
    "progress_signal": "For explicit W,k, no diagonal walk of T_W^k with a hub mask of size at least three certifies failure. Prioritize odd circumferences, where the proposed list obstruction can actually occur."
  },
  {
    "idea": "Reduce the odd necklaces of fully guarded Kempe rails to two rail-parity cases.",
    "why": "For rail length j≥2, both endpoint colors must avoid both pole colors. With different pole colors the endpoints agree exactly when j is even; with equal pole colors any allowed endpoints extend. Assigning every guard the missing color satisfies all rail corners. Thus m=2 and m=3 cover all m≥2.",
    "compute": "Fix the hub at 0. Store (u_i,v_i,b_i,L_i,R_i), where L_i,R_i are the two outer neighbors' colors at b_i. Apply the exact rail relation and the inner-cycle inequality. Scan each outer path using the test that predecessor, fan apex and successor are distinct at each internal vertex; at each junction test its two outer and two inner neighbors.",
    "progress_signal": "A zero Boolean trace of (T_{m,s}T_{m+1,t})^k T_{m,s} certifies the necklace. The final unpaired sector matters: deleting it tests an even necklace instead."
  },
  {
    "idea": "Reuse guarded-path tables for the open two-pole V/H strips and the cyclic E/B/R strips, with different closure tests.",
    "why": "With unequal fixed poles, a doubly marked V tile forces its terminals apart, whereas a doubly marked H tile forces them equal. In the cyclic construction the R cap forces unequal poles and the E cap forces consecutive outer tips apart. Partly marked paths must retain their extra coloring choices.",
    "compute": "For the open strip, run both pole-color orbits, (0,0) and (0,1), carrying the two pole masks and the current separator's color and mask. For the cyclic strip, fix only the hub and transfer on (s_i,t_{i-1}) with masks, accumulating the hub mask. Enumerate unrestricted local assignments wherever the guarded-path relation does not apply.",
    "progress_signal": "An open word must reject in both pole runs. A cyclic word must have no closed walk with a three-color hub mask. Either calculation at explicit parameters is sufficient; a parity contradiction conditional on unequal poles is not."
  },
  {
    "idea": "Screen slit hexagonal bipyramids, flipped double-pentagon blocks and notched wheel sectors with the same 64-state cyclic interface.",
    "why": "These different tiles all meet their neighbors only at the fixed hub and one rim vertex per seam. Deletions and flips expose degree-two or degree-three vertices whose exact constraints can be computed before composing any tiles.",
    "compute": "For each tile enumerate feasible records (left color, right color, left mask, right mask, hub mask), checking every private vertex at min(degree,3). On states (rim color,incoming mask), match the left color, require at least three colors in the union at that seam, and emit the right color and mask. Keep the hub mask as a transition label. Notched tiles of large depth can be built layer by layer.",
    "progress_signal": "Search each tile alphabet under its stated size and parity restrictions. A powered word with no diagonal label of size at least three certifies failure; the bare five-rim wheel is a positive control with 120 valid labeled maps."
  },
  {
    "idea": "Compute the exact minimum deficiency for periodically slit stacked tetrahedron chains.",
    "why": "The slit can destroy the parent's period-four coloring, and all surviving edges still span at most three indices. This gives a low-width test that measures failure over all maps, not just over inherited colorings.",
    "compute": "For an explicit word over 2, 3 and 3*, construct its surviving edges and scan vertices in order. Retain the last three colors, processed open-neighbor masks and neighbor counts capped at three. Charge one when a forgotten vertex's mask size is below its capped count; minimize over all four choices at introduction. For powered words, carry the pending cross-step deletion from a length-two step.",
    "progress_signal": "A final minimum of at least one, accompanied by the word, exponent and min-plus calculation, is a counterexample. A minimum of zero gives a witness by backtracking."
  },
  {
    "idea": "Search the periodically toothed square strips; drop the capped three-row A/B strips as a counterexample target.",
    "why": "The capped strips have a uniform witness: color column i by i+(0,1,2,1) modulo 3, use color 3 on square hubs, and give insertions the missing color. Every square sees three corner colors; non-cap grid vertices see two different horizontal colors and a hub, and the guarded cap faces satisfy their corners. The tooth's two exposed degree-three corners do not have that horizontal guarantee.",
    "compute": "For each fixed 20-bit tooth mask M, eliminate insertions by the rainbow-corner test. Build even- and odd-column transfers on the colors and incoming masks of the three shared grid vertices. Check internal and departing vertices, starting with empty incoming masks and checking the last cut after the final column.",
    "progress_signal": "A zero Boolean scalar u(E_M O_M)^n f certifies an explicit toothed strip. Start with masks marking the tooth's bottom triangle while leaving both top corners unguarded, so the bottom side cannot absorb the forced monochromatic edge."
  },
  {
    "idea": "Share a two-spoke transfer between hexagonal flip necklaces and signed double-fan disks.",
    "why": "The p=q=1 signed fans are already among the 14 labeled hexagon triangulations. Test those tiles once. Other hexagon flips change a local degree-two constraint into a three-color constraint; longer signed fans test whether that distinction propagates farther.",
    "compute": "Fix the hub color. At a seam retain the inner and outer mark colors and their incoming neighbor masks. Enumerate the sector, checking private vertices at their actual degree threshold, and union masks at departing marks. Label each transition with all inner-path colors seen by the hub. For longer fans, scan each path with two consecutive colors rather than enumerating the entire path.",
    "progress_signal": "A cyclic product with no diagonal hub mask of size at least three is decisive. For a fixed word, repetition of the full mask-labeled matrix power excludes all remaining exponents if none accepts a counterexample."
  },
  {
    "idea": "Use triangular-interface tables for punctured tetrahedron–octahedron trees and the three patched ports of a pentagonal wheel.",
    "why": "These searches can combine constraints across several branches, but three-port tables are costlier than edge tables. They also account for the main pitfall: filling a face can repair a deficient corner rather than just constrain its color.",
    "compute": "Record surviving port colors and, at each port, the mask and capped count of neighbors strictly inside the patch. Match child colors, union masks, add counts from disjoint interiors, and count block edges once. Test each forgotten vertex at its actual capped degree. In the punctured tree omit the deleted vertex throughout; in the wheel join all three terminal tables to the same six-vertex coloring.",
    "progress_signal": "An empty root join plus its realizing attachment tree or three patch words certifies failure. Enumerate by height using distinct whole tables; a fixed point with no rejecting root proves the corresponding family cannot supply a counterexample."
  }
]
