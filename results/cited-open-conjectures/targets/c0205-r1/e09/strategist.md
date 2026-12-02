[
  {
    "idea": "At (k,n)=(3,14), test h=10 with heavy forest P5 ⊔ P4 ⊔ P3 ⊔ P2, where Pi has i vertices. Give P5 three X vertices and P3 two Y vertices, and direct every heavy edge Y→X.",
    "why": "This retains P5 and P2 from the strongest self-converse near miss, but the unique P5 has unequal color classes. No reversal can exchange X and Y in this forest, regardless of the interface. All four components have slack in the fragment-capacity bound.",
    "compute": "Enumerate the 7,350 three-edge X→Y matchings before quotienting by color-preserving forest automorphisms. Every high degree is 4, so each matching fixes the row and column sums of both internal adjacency matrices. Screen the ten heavy arcs for individual cut support, then require all ten witnesses in the same pair of matrices.",
    "progress_signal": "Ten individually supported arcs on one matching would improve on the symmetric search. Count a hit only with adjacency rows, all 106 deletion-set connectivity checks, and ten sole-crossing cuts; every other arc is critical by degree."
  },
  {
    "idea": "At (3,14), test the unbalanced (x,y,h,t)=(6,8,11,3) profile with all excess indegree concentrated at a vertex v of indegree 6 having just one heavy predecessor u.",
    "why": "The other five predecessors of v must be all five vertices of X distinct from v. Thus any witness for u→v has L contained entirely in Y: an X vertex in L would send a second arc to v. This targets a specific failure of the paper’s k=2 fragment lemma, rather than another forest shape.",
    "compute": "Fix the three-edge interface matching. First test |L|=3, the smallest possible Y-only side: a vertex in L other than u needs four successors in L∪S. Enumerate (u,v,L,S) modulo the matching stabilizer, with |S|=2 and u→v the sole exit from L to R. Complete the adjacency by SAT; for each removable heavy arc, forbid retaining it together with three internally disjoint bypasses found in that model. Larger Y-only sides can be tested in separate batches.",
    "progress_signal": "Record which rooted cuts extend to a strongly 3-connected adjacency and how many of the other ten heavy arcs are critical together. A positive certificate needs all eleven cuts in one adjacency; an exhaustive failure at |L|=3 excludes only that witness size."
  },
  {
    "idea": "At (4,20), use two disjoint blocks A and B, each with vertices x0,…,x4 and y0,…,y4. Make the only interblock arcs the four A.yi→B.xi and four B.yi→A.xi for i=1,…,4.",
    "why": "Each direction is a four-edge matching cut. Deleting the tails of the other three arcs immediately certifies any chosen crossing arc, so eight heavy witnesses coexist before the interiors are chosen. The blocks share no gateway vertex, and no bandwidth restriction is needed.",
    "compute": "Give each x outdegree 4 and indegree 5, and each y the reverse. Use only x0→y0 and x1→y1 as the interface in A, and x0→y1 and x1→y0 in B. In each block the X→X and Y→Y matrices are complete loopless matrices minus two entries each: at most 4^4 choices together. Their margins force exactly three internal Y→X arcs, with at most 3! realizations. This bounds the full search by 2,359,296 block pairs before symmetry or forest pruning. Test the six internal heavy arcs first.",
    "progress_signal": "Track the maximum number of the six internal arcs jointly critical in a strongly 4-connected pair. Six gives a candidate with eight explicit crossing witnesses already known; publish the adjacency, the six remaining cuts, and the results for all 1,351 deletion sets."
  }
]
