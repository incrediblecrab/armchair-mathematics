[
  {
    "idea": "Reduce minimum outdegree six to a gap-one root without a SAT search.",
    "why": "At a gap-two root v, let A=N(v), B=T(v), and t(c)=|N(c)∩A|−2 for c∈A. Then |A|=6, |B|=4, every t(c)≥0, and Σt≤3. These bounds force a tight child a whose two successors K inside A satisfy Σ_{c∈K}t(c)≤1.",
    "compute": "Prove the six-vertex claim by cases. If some t(c)≥2, then c points to at least four of the other five vertices; choose a tight a not pointing to c. At most one unit of excess remains elsewhere. Otherwise let m≤3 count the vertices with t=1. There are exactly 3−m missing pairs in A, fewer than the number of pairs among the 6−m tight vertices. A tight-to-tight arc gives the required a.",
    "progress_signal": "Formalize N(a)=B∪K. At most 6+1 arcs go from B into N(a): six inside B and at most Σ_{c∈K}t(c) into K. Gap at least two at a would require eight. Thus a is a degree-six, gap-one root in any all-bad graph of minimum outdegree six."
  },
  {
    "idea": "Combine weighted arc deletion, subset expansion, and reversal into one inverse-matrix test.",
    "why": "For the first-minus-second matrix M of a smallest positive rational weighted obstruction, moving a bad weight to its first zero coordinate proves Mz≥0 implies z≥0: restriction to the surviving support can only remove second neighbors. Hence H=M⁻¹ exists and is nonnegative. The reversal has matrix Mᵀ and the same extremal parameters.",
    "compute": "Minimize template arcs after order. For each proper S⊊N(v), set C=S∪⋃_{u∈S}N(u). Test deletion with weights H(e_j+ε·1) to prove (2·1_S−1_C)ᵀH≤0 coordinatewise. Apply the same proof to Hᵀ on the reversal.",
    "progress_signal": "The single-arc specialization must give (1+e)H[u,j]≥1[j=v]+Σ_{p∈Q}H[p,j], where Q consists of second neighbors private to u and e indicates an alternate two-step path to u. In particular H[u,v]≥1/2 on every arc v→u. This is a general necessary condition, not a proof of P."
  },
  {
    "idea": "Search degree-six balls with exact exterior incidence masks and arc-minimal row constraints.",
    "why": "For A=N(v), B=T(v), and K={v}∪A∪B, only B can point outside K. Let m_I count exterior vertices whose incoming neighbors from B are exactly I. The exterior contribution to the closure of any retained child row S is exactly Σ_{I∩S≠∅}m_I. This preserves private targets and both gap bounds.",
    "compute": "First check the reported obstruction: a and every t∈T point to all of B, so the same exterior count is subtracted from their core gaps 10 and 5. No completion of that core can put both gaps in {1,2}. Then encode minimum degree, child gaps, and all proper-subset expansion inequalities. Gap one needs 31 nonempty masks; gap two needs 15. In the latter case missing pairs in A, absent A→B arcs, and total child degree excess sum to three, so each b has a degree-six parent and at most five exterior targets.",
    "progress_signal": "A Lean-checkable UNSAT certificate for gap-one roots, together with the rerooting lemma, excludes minimum degree six in an order-then-arc-minimal counterexample. A feasible mask assignment establishes only a surviving local configuration."
  },
  {
    "idea": "Use vertex-deletion closure to force a gap-one core.",
    "why": "For Q⊆N(v), let L_v(Q) be the old second neighbors whose every intermediate lies in Q. Deleting D while retaining v loses exactly (T(v)∩D)∪L_v(N(v)∩D) from T(v). Thus a surviving vertex made good by deletion triggers the rule Q⇒v when |Q|≥g(v)+|L_v(Q)|.",
    "compute": "Prove that closure from every singleton is the whole vertex set in a minimum-order counterexample: deleting a nonempty proper closed set would have to trigger a rule outside it. Deduce that the gap-one vertices H send an arc into every vertex, with no private second target via the head of that arc.",
    "progress_signal": "A first Lean target is |H|≥4. Incoming coverage would force an H of size at most three to be a directed triangle. Deleting H requires a survivor with |N(v)∩H|−|T(v)∩H|≥2, but a survivor pointing to two triangle vertices reaches the third in two steps and cannot point to all three."
  },
  {
    "idea": "Prune first-neighborhood orientations before introducing exterior variables.",
    "why": "At a minimum-degree root write k=|A|−|B|, D(t)=N(t)∩A, and L={t∈A:|D(t)|=k}. Each tight t∈L points to all of B. Retaining only B at t gives |E|≥|B| for E=(⋃_{b∈B}N(b))∖B, while asymmetry gives E∩L=∅.",
    "compute": "Prove the rejection test |T_A(t)∩L|≥k+|D(t)∖L| for any tight t, where T_A is computed in the induced graph on A. The disjoint sets E∖D(t) and T_A(t)∩L would then give t at least |N(t)| second neighbors. Enumerate six-vertex orientations up to isomorphism and apply this test before the mask search.",
    "progress_signal": "A certified list of surviving internal orientations measures the pruning directly; the test does not assume that every degree-six ball has a good child."
  },
  {
    "idea": "Reduce the weighted obstruction search to templates with no proper nonsingleton module.",
    "why": "For a module, every member's weighted gap is its internal gap plus the same external gap. A two-step path cannot leave and return to the module, and a path with one internal step cannot create an external second neighbor.",
    "compute": "Extend the verified blow-up identity to fibers with internal arcs. In a minimum-order weighted obstruction, a proper module has an internally good member, so its external gap is positive. Contract the module with weight equal to its total weight. For ordinary order-then-arc minimization, first erase internal arcs: members stay bad and outsiders cannot gain second neighbors.",
    "progress_signal": "A Lean contraction lemma rules out proper nonsingleton modules in a minimum-order weighted obstruction; the erasure lemma forces every proper module of an ordinary arc-minimal obstruction to be independent."
  },
  {
    "idea": "Extend a certificate on a radius-two ball by a flow from its first layer to its second.",
    "why": "A certificate supported on K={v}∪A∪B must cover exterior first-neighbor contributions from B. If b points to an exterior z, every a∈A pointing to b has z as a second neighbor. A capacity at a prevents counting that contribution twice.",
    "compute": "On the induced ball solve the rational LP y≥0, Σy=1, yᵀM_K≤0, with nonnegative flow on A→B having row sums at most y_a and column sums at least y_b. Prove zero-extension by summing flow into the b that point to each fixed exterior target.",
    "progress_signal": "A feasible rational solution, cleared to integers, excludes every completion of that ball. Infeasibility rejects only this certificate construction."
  },
  {
    "idea": "Test whether certificates for single-vertex deletions can be pooled.",
    "why": "A certificate for G−z, padded by zero at z, has nonpositive residual in every column of G except possibly z. Restoring z preserves old first neighbors in retained columns and can add second neighbors.",
    "compute": "Start with the 76 strongly connected five-vertex templates. For each graph solve one rational LP over padded deletion certificates yᶻ, allowing zero vectors, with total mass one and (Σ_z yᶻ)ᵀM(G)≤0. If all pass, test the reported seven-vertex template with a maximum-entry-29 witness.",
    "progress_signal": "Exact infeasibility on a known positive case falsifies this induction rule. Feasibility yields a checkable pooled certificate, not evidence that the rule always succeeds."
  },
  {
    "idea": "Use delete-and-clone exchanges to block repairs in a fixed-order counterexample.",
    "why": "In H=G−z every surviving gap is nonnegative. Cloning u repairs H exactly when every zero-gap row points to u and no gap-one row has u as a second neighbor. Both tests must use neighborhoods in H.",
    "compute": "First prove that every repair has total degree d_H(u)≥d_G(z), since otherwise cloning saves arcs. Then maximize twin pairs after minimizing order and arcs, and choose z of maximum total degree with smallest twin class among ties. Equality forces a repair u to be nonadjacent to z and of maximum degree; cloning a non-twin would gain more twin pairs than deleting z lost.",
    "progress_signal": "For the selected z, the repair set should equal its surviving twins. This gives a full-graph rejection test without constructing each clone graph."
  },
  {
    "idea": "Certify robustness under missing cross-block arcs on the reported degree-six example.",
    "why": "Weights 4 on T and B, 5 on C, and zero on v and a balance each column: the first and second totals are both 28 on T and B, 20 on C and a, and zero on v. Only second neighbors of positive-weight rows need to retain witnesses.",
    "compute": "Delete an arbitrary matching independently from each of T→B, B→C, and C→T. Check internal second paths directly. Each required cross-block second path has at least four candidate intermediates before deletion, and at most two are spoiled for a fixed source and target.",
    "progress_signal": "The unchanged certificate proves the result for a family whose blocks need not remain modules. This is a low-cost robustness lemma, not an exclusion of general degree-six balls."
  }
]
