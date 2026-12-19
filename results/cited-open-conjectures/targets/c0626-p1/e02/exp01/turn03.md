```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from math import prod
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# In a fixed aggregate class, a witness made of whole triples plus residual
# edges works for every distribution of the whole triples within the low rows.
E = list(combinations(range(7), 2))
idx = {e:i for i,e in enumerate(E)}
def level(i,j):
    return 2*i+j

@lru_cache(None)
def allocations(n, bounds):
    if not bounds:
        return ((),) if n == 0 else ()
    return tuple((v,)+w for v in range(max(0,n-sum(bounds[1:])),min(n,bounds[0])+1)
                 for w in allocations(n-v,bounds[1:]))

def factors(d, i=0):
    if not d:
        yield ()
        return
    for row in allocations(d[0],tuple(min(2,v) for v in d[1:])):
        rest = tuple(v-x for v,x in zip(d[1:],row))
        if max(rest,default=0) > 2*max(0,len(rest)-1):
            continue
        lits = tuple(level(idx[i,i+j+1],v) for j,v in enumerate(row) if v)
        for tail in factors(rest,i+1):
            yield lits+tail

patterns = defaultdict(list)
for L in (6,9):
    for units in allocations(2*L//3,(L//3,)*7):
        d = tuple(3*v for v in units)
        sig = (L//3,tuple(v%3 for v in units[:3]))
        patterns[sig].extend(factors(d))
patterns = {s:p for s,p in patterns.items() if p}
print("residual factors by length:", {L:sum(len(p) for (j,h),p in patterns.items() if 3*j==L)
                                      for L in (6,9)},flush=True)

def coeffs(m):
    a=[1]
    for _ in range(m):
        a=[sum(a[i-j] for j in range(3) if 0<=i-j<len(a)) for i in range(len(a)+2)]
    return a
R,B=coeffs(21),coeffs(4)
byq=defaultdict(list)
for c in combinations_with_replacement(product(range(3),range(9)),3):
    q=sum(a+b for a,b in c)
    if not 8<=q<=22:
        continue
    # Compute ALL compatible residual signatures from admissible triple counts.
    ok=set()
    for y in product(*(range(a+1) for a,b in c)):
        sy=sum(y)
        for z in product(*(range(b+1) for a,b in c)):
            rem=12-sy-sum(z)
            if rem in (0,2,3):
                ok.add((rem,tuple((y[i]-sy-z[i])%3 for i in range(3))))
    if (0,(0,0,0)) in ok:
        continue
    w=len(set(permutations(c)))*prod(B[b] for a,b in c)*R[66-3*q]
    byq[q].append((c,w,frozenset(ok & patterns.keys())))

start=monotonic()
for q,rows in sorted(byq.items()):
    r=66-3*q
    # Monotonicity means sum of residual capacities >= r suffices.
    card=CardEnc.atleast(list(range(1,43)),bound=r,top_id=42,encoding=EncType.totalizer)
    sels={s:card.nv+i+1 for i,s in enumerate(patterns)}
    clauses=card.clauses+[[-level(i,2),level(i,1)] for i in range(21)]
    for s,ps in patterns.items():
        clauses.extend([[-sels[s]]+[-v for v in p] for p in ps])
    groups=defaultdict(list)
    for c,w,s in rows:
        groups[s].append((c,w))
    proven=[]; openrows=[]; unknown=[]
    with Solver(name='g4',bootstrap_with=clauses) as sol:
        for s,items in sorted(groups.items(),key=lambda z:len(z[0])):
            if any(t<=s for t in proven):
                continue
            if monotonic()-start>200:
                unknown+=items
                continue
            sol.conf_budget(1800)
            ans=sol.solve_limited(assumptions=[sels[h] for h in s])
            if ans is False:
                proven.append(s)
            elif ans is True:
                cap=[sum(v in set(sol.get_model()) for v in (level(i,1),level(i,2))) for i in range(21)]
                assert sum(cap)>=r
                assert not any(all(cap[(v-1)//2]>=(v-1)%2+1 for v in p)
                               for h in s for p in patterns[h])
                openrows+=items
            else:
                unknown+=items
    print("q",q,"signature families",len(groups),"of",len(rows),"classes;",
          "proved",len(rows)-len(openrows)-len(unknown),
          "short-pattern survivors",len(openrows),"budget inconclusive",len(unknown),
          "surviving/inconclusive weight",sum(w for c,w in openrows+unknown),flush=True)
```
