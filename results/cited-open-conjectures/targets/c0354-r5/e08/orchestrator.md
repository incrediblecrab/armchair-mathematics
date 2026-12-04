{
  "action": "deepen",
  "reason": "Target the first unresolved case, (n,p,q)=(14,2,2). A 2,047-set witness must escape all six product splits. Left shifting reduces each escape condition to at most 11 explicit sets, without restricting the search to a construction.",
  "hypothesis": {
    "idea": "Branch on the rank at which a shifted family escapes each product. For split i=0,…,5 put a=2+2i. A rank-r set lies outside that product exactly when its prefix count on [a] is below T=max(2+i,r−(5−i)). Put t=min(a,r,T−1). If 0≤t and r−t≤14−a, define G(i,r)=[t]∪{a+1,…,a+r−t}, with empty intervals allowed.",
    "why": "G(i,r) is itself outside the product and is obtainable by left shifts from every rank-r outsider: it takes the largest permitted prefix count and the earliest positions in each block. Thus a shifted family escapes split i if and only if it contains one of these gates for r=2,…,12.",
    "compute": "Start with splits 2 and 3, both of size 2,046. For each split not already escaped by a forced gate, branch on the first included gate in rank order, excluding earlier gates. Prune incompatible forced types and use integer conflict-clique covers on their common neighborhood. Finish surviving branches by exact weighted clique search. Return a pair-tested type list of weight at least 2,047, or replayable branch bounds proving none exists."
  }
}
