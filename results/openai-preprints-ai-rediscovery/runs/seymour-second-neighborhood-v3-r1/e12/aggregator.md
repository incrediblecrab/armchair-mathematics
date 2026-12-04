[
  {
    "idea": "Combine inverse-column boundary weights with fixed-weight pair repair and a leakage-free Hall test.",
    "why": "This directly targets the log's main unresolved obstruction: obtaining profitability and avoidance of the entire forced incoming closure simultaneously. It requires no incompatible arc-extremality assumptions.",
    "compute": "Set w=B1, m=max_i B[i,v]/w[i], z=mw-B[:,v], and D={i:z[i]=0}. Prove v survives. On H=V\\(D∪{v}), use t=z[v] and compute the fixed-t closure J. Prove J consists of old predecessors of v and b[i]+t>=m on J. Restrict owners to E={o outside J: o belongs to every R[i], i in J}; one rational min-cut finds a profitable O⊆E. If this fails, retain the Hall certificate and test the full strict leakage budgets rather than concluding repair is impossible.",
    "progress_signal": "A verified smaller strict graph, or explicit Hall obstructions showing which profitable owners the forced closure blocks."
  },
  {
    "idea": "Replace the missing circulation in clean-to-light selection by a capacity-constrained local matching.",
    "why": "Upper bounds on incoming and outgoing margins suffice for the residual-cost argument; equal margins are unnecessary. This weakens the currently unproved hypothesis and has a small linear-programming first step.",
    "compute": "First generalize DeletionPartner.residual_bound to nonnegative flows whose two margins are bounded above by y. For a deletion dual y, let D be the predecessors of d, T its exact second predecessors, and normalize y(D)-y(T)=1. Jointly solve for y and a flow on arcs internal to D with both margins at most y and total mass at least one.",
    "progress_signal": "A compiled margin-inequality lemma followed by either a clean-to-light witness or a rational cut certificate identifying the remaining matching obstruction."
  },
  {
    "idea": "Complete an entire incomplete layer pair and transfer its certificate back.",
    "why": "Batching shares second-neighbor losses that singleton insertion counts separately. For a fixed four-layer Z/6 template with two incomplete pairs, testing all fillings of either pair costs at most 128 completions.",
    "compute": "Recompute all direct-or-two-step offset unions after each completion. First test Q_completed>=Q entrywise. Where that fails, solve Q_completed P>=ZQ with P,Z>=0 and no zero row of Z, using BatchTransfer.strict_transfer. Obtain an explicit rational dual for each successful completion and transport it back; do not rely solely on the unformalized census.",
    "progress_signal": "A checkable dual covering an unresolved template or an entire certified box; failure of every completion only rejects this transfer mechanism."
  },
  {
    "idea": "Apply the parity-mode inverse test before further symmetric enumeration.",
    "why": "This cheaply examines directions discarded by orbit averaging. It can expose support descent even when the ordinary quotient admits strict positive weights.",
    "compute": "For each remaining Z/6 template form even and odd signed-block sums E,O, then Q+=E+O and Q-=E-O. Prove that vertex minimality requires both to be invertible and Q+ inverse >= absolute value of Q- inverse entrywise. Construct a rational boundary descent when the parity matrix is singular or its inverse has a negative entry.",
    "progress_signal": "An explicit strict graph on fewer parity fibers. This excludes minimum order, not strictness of the original template; finish an exclusion only when the smaller target is separately certified."
  },
  {
    "idea": "Merge joint-mask pruning with orbit-level private-return budgets.",
    "why": "Joint removals detect endpoints protected against every singleton removal. The elementary lightest-layer test is cheap; inverse-entry budgets provide a stronger second-stage filter under minimum-layer, minimum-offset assumptions.",
    "compute": "First prove that removing mask D from A[i,j] preserves strictness at the original weights whenever j is lightest and the total number of lost reached offsets is at least 2|D|. Then prove the aggregate deletion bound sum_l L[i,l]/|A[d,l]| <= 4|A[i,d]|B[d,d]. On fixed-degree unresolved boxes, combine forced loss lower bounds with B>=0 and Q_lower B<=I<=Q_upper B in a rational LP.",
    "progress_signal": "A mask witnessing strict descent, or an exact infeasibility certificate excluding a box as the location of a minimal strict template."
  },
  {
    "idea": "Construct Hall routings whose aggregate divergence equals an inverse entry.",
    "why": "This converts minimum-arc cuts into an actual transport object instead of assuming circulation. Endpoint capacities charge overlapping reachability only once per source row.",
    "compute": "Fix k→d, w=B[:,k], and y=B[l,:]. In row v route owner supplies 2w[u], subtracting one at (v,u)=(k,d), into {u}∪F[u] with endpoint capacities w. Prove feasibility from the pruning cuts, then verify that the y-weighted aggregate has divergence B[l,k](e_l-e_d). Test source-sink cuts using unions of reachable endpoints, not sums of their separate sizes.",
    "progress_signal": "A compiled divergence identity and either a violated necessary cut inequality or explicit routings confirming that the proposed bottleneck is insufficient."
  },
  {
    "idea": "Compare the complete proper-deletion cone of a directed triangle with its full-deletion cone.",
    "why": "This merges the duplicate triangle proposals while avoiding misleading comparisons between selected rays. The triangle's lack of a sink is precisely where the logged pair-absorption argument stops applying.",
    "compute": "For each proper directed triangle H, introduce nonnegative dual variables for every recomputed deletion G\\S, with empty≠S⊊H. Extend them by zero, normalize combined mass, and require restored residuals on H to be nonpositive. Compare exact feasibility after also allowing S=H. Small strong graphs provide calibration, not new exclusions of already resolved classes.",
    "progress_signal": "A genuine triangle-only gain: an exact separating certificate for all proper-deletion combinations and explicit gluing coefficients after admitting full-triangle deletion."
  },
  {
    "idea": "Use forward and reverse deletion supports to force incompatible determinant signs.",
    "why": "This offers a relatively cheap structural obstruction that does not require finding gluing coefficients. Unique perfect matchings can determine signs directly from support patterns.",
    "compute": "Prove that a strict positive weight vector and nonzero nonnegative deletion-dual rows force det(YM)>0, hence sign(det Y)=sign(det M). Apply the same argument to reverse-graph rows Z and M transpose. Search exact deletion cones for support patterns forcing opposite signs, beginning with supports having a unique perfect matching.",
    "progress_signal": "Two support-forced opposite determinant signs, with exact deletion duals and a verified determinant-sign lemma."
  },
  {
    "idea": "Bound joint deletion losses using a two-vertex complementary minor.",
    "why": "This extends the logged singleton singular-deletion result to targets with multiple deleted intermediates. Its applicability is narrower because it requires two zero inverse diagonal entries.",
    "compute": "Under minimum-arc assumptions, take distinct d,e with B[d,d]=B[e,e]=0. Prove that each surviving source's jointly lost target set L satisfies |L|<=4 min(B[d,e],B[e,d]) by pruning both owners together. Then use Jacobi's identity to derive |L|^2<=-16 det(M[H,H])/det(M), H=V\\{d,e}.",
    "progress_signal": "A compiled joint-loss bound; a singular complementary minor then certifies preservation of surviving second neighborhoods, without claiming that preservation alone yields a contradiction."
  }
]
