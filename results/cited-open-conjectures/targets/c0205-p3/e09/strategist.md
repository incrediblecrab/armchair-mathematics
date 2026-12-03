[
  {
    "idea": "At (n,k,p,d,q)=(14,3,0,7,3), search the two seven-vertex shores before searching the heavy forest.",
    "why": "Let X be the outdegree-3 shore and Y the indegree-3 shore. The three X→Y arcs form a matching. Three disjoint paths from any x in X to any y in Y must each use a different matching arc exactly once. Thus x needs three internally disjoint routes to the three gate tails inside X, and y needs the reverse fan from the gate heads inside Y. These tests do not depend on any heavy arc.",
    "compute": "Generate seven-vertex X shores with internal outdegree 2 at the three gates and 3 elsewhere; reverse the construction for Y. Keep 16 fan-valid types per side, favoring distinct source SCCs after deletions. For each pair solve for the ten Y→X arcs. For every T⊆X of size at most two, each source SCC of X−T must receive heavy arcs from at least 3−|T| distinct Y vertices. Impose the dual quota on sink SCCs of Y−T, and require slack degrees exactly 4. Given the fans, these quotas are sufficient: after any two deletions every surviving X reaches every surviving Y, and the quotas supply access into X and out of Y.",
    "progress_signal": "Count how many of the ten heavy arcs individually break a quota when removed. Ten is decisive for a fan-valid pair: all other arcs already have a tight tail or head. Exhausting 256 shore pairs excludes only those pairs."
  },
  {
    "idea": "Look for a counterexample hidden by the choice of diagonal matching in a bipartite adjacency matrix.",
    "why": "The intact connectivity test on B=I+A is independent of which perfect matching is declared diagonal. A different matching can therefore eliminate joints without weakening connectivity. The exact obstruction is computable: every entry removable without breaking expansion must become diagonal, and no diagonal may pair two lines of degree k+1.",
    "compute": "Try (n,k)=(16,3) and (18,4). Starting from K(n,n), use seeded edge-deletion orders preserving both a perfect matching avoiding tight–tight pairs and |N(U)|≥|U|+k for every row set with 1≤|U|≤n−k. At each retained matrix compute the set F of expansion-preserving deletions in one subset scan: an entry is essential exactly when it is the sole incidence into its column from some U attaining equality. Find a perfect matching M avoiding tight–tight pairs and maximizing |F∩M|.",
    "progress_signal": "Record the minimum |F−M|, not the joint count for an arbitrary diagonal. Zero gives an explicit candidate: contract M and read every nonmatching entry as an arc. A positive optimum rules out every diagonal of that matrix in one computation."
  },
  {
    "idea": "Search for a common two-vertex blocker that certifies a whole path of arcs at once, rather than a separate seam for each heavy arc.",
    "why": "Suppose deleting S={a,b} leaves ordered vertices v1,…,vm whose only forward arcs are vi→v(i+1), all present. Every path arc is then the sole arc leaving its prefix in D−S. Backward arcs can raise the indegree or outdegree of an interior vertex without invalidating any of these certificates.",
    "compute": "For k=3, try n=16,18 and backward spans w=3,4. Allow vi→vj for 1≤i−j≤w and arbitrary arcs incident with a or b. Force v1→a,b and a,b→vm, as the minimum degrees require. Search the remaining arc choices by SAT with no joint. On a failed intact deletion, require an arc across the failed cut. On a removable arc xy, forbid selecting xy together with all arcs of three internally vertex-disjoint replacement paths in D−xy.",
    "progress_signal": "Among joint-free candidates passing every intact deletion, count the heavy arcs off the prescribed path that still lack blockers; the path arcs are certified by construction. For a hit from any search, export the arc list, degree pairs, forward and reverse reachability for every |S|<k, and a sole-crossing partition for every arc. Until then the evidence favors a joint, not a counterexample."
  }
]
