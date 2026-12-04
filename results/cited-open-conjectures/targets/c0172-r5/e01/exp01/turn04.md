REPORT:
**The width-4-to-6 collar hypothesis is ruled out.** Every finite collar word on the \(h=1\) guarded strip admits a coloring satisfying Conjecture 1.4. This excludes the entire tested family, not just words up to a depth cutoff; it does not settle the conjecture for other near-triangulations.

The search attached one new vertex to a consecutive boundary arc at each step, keeping the boundary length between 4 and 6. Exact enumeration of the starting strip gave just three boundary patterns up to color renaming: `0101`, `0102`, and `0121`. With those labels fixed, they had respectively **158, 144, and 144** completions satisfying every vertex.

The inductive certificate consisted of **613 whole witness tables**: 8 at width 4, 65 at width 5, and 540 at width 6. Each row recorded boundary colors and which vertices were guaranteed to see three colors in their **open** neighborhoods. A departing vertex had to meet its requirement; at termination, a degree-two vertex needed only its two neighbors to differ. Forgetting some previously seen colors could discard witnesses but could not create one. Rows from different collar words were never pooled.

Every certificate table contained a terminally valid row. All **10,759** permitted transitions out of those tables were rechecked: every successor contained a certificate table up to boundary symmetry and weakening of guarantees. The initial table was covered, so induction excludes a rejecting word of any length.
