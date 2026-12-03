```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from pysat.solvers import Solver
from time import monotonic

types = {
    0: ("62", ""),
    1: ("5111", "056 157 267"),
    5: ("41111", "045 146 247 157 067"),
    6: ("41111", "045 146 356 247 067"),
}
def setup(g,t):
    groups=[]; i=0
    for n in map(int,g):
        groups.append(frozenset(range(i,i+n))); i+=n
    triples=[frozenset(map(int,s)) for s in t.split()]
    S=triples+[frozenset(e) for e in combinations(range(8),2)
               if not any(set(e)<=l for l in groups+triples)]
    assert len(S)==12
    return groups,S

def orbits(groups,S):
    aut=[]
    gs=set(groups); ss=set(S)
    for p in permutations(range(8)):
        if {frozenset(p[i] for i in g) for g in groups}!=gs: continue
        perm=[frozenset(p[i] for i in s) for s in S]
        if set(perm)==ss: aut.append([S.index(s) for s in perm])
    todo={e for e in combinations(range(12),2) if S[e[0]].isdisjoint(S[e[1]])}
    reps=[]
    while todo:
        i,j=min(todo)
        orb={tuple(sorted((p[i],p[j]))) for p in aut}
        reps.append((i,j,len(orb))); todo-=orb
    return reps

def incidence(S,i,j):
    # Index 0 is q. Every blue pair has a unique line label in {reds,p}.
    B=[S[i]|S[j]]+[v for k,v in enumerate(S) if k not in (i,j)]
    V={}; C=[]; pairs=list(combinations(range(11),2))
    for a,b in pairs:
        vs=[]
        for h in sorted(set(range(9))-B[a]-B[b]):
            v=V[a,b,h]=len(V)+1; vs.append(v)
        C.append(vs); C.extend([-v,-w] for v,w in combinations(vs,2))
    for a,b,c in combinations(range(11),3):
        for h in set(range(9))-B[a]-B[b]-B[c]:
            x,y,z=V[a,b,h],V[a,c,h],V[b,c,h]
            C.extend(([-x,-y,z],[-x,-z,y],[-y,-z,x]))
    for h in range(8):
        C.append([v for (a,b,k),v in V.items() if k==h])
        # Every off-p line has at most five blue points (including q).
        for a in range(11):
            C.extend([-v for v in group] for group in combinations(
                [V[a,b,h] for b in range(a+1,11) if (a,b,h) in V],5))
    return V,C

start=monotonic()
for typ,(g,t) in types.items():
    G,S=setup(g,t)
    reps=orbits(G,S)
    ct=Counter(); details=[]
    for i,j,n in reps:
        V,C=incidence(S,i,j)
        with Solver(name='cadical195',bootstrap_with=C) as sol:
            ok=sol.solve()
            ct[ok]+=n
            if ok:
                model={x for x in sol.get_model() if x>0}
                qtags=tuple(h for (a,b,h),x in V.items() if a==0 and x in model)
                details.append((i,j,n,''.join(map(str,qtags))))
    print("type",typ,"supports",["".join(map(str,sorted(v))) for v in S],
          "anchor reps",len(reps),"labelled SAT/UNSAT",dict(ct),
          "SAT reps with first ten q-tags (8=p)",details,
          "seconds",round(monotonic()-start,1),flush=True)
```
