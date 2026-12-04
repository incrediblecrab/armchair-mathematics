```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import prod
from time import monotonic
from pysat.solvers import Solver

# Continue with no symmetry between rows. Certify the obstruction on
# the smallest useful restrictions first; split bit symmetry later.
bad3 = [(1,1,1),(1,6,6),(2,5,5),(2,5,6),(2,6,6)]
bad3 += list(combinations_with_replacement(range(4,7),3))
bad3 += [(3,a,b) for a,b in combinations_with_replacement(range(4,7),2)]
bad4 = [(1,1,2,6),(1,1,3,6),(1,1,4,6),(1,1,5,6),
        (1,2,4,6),(1,3,3,6),(2,2,3,5),(2,2,3,6),
        (2,2,4,5),(2,2,4,6),(2,3,3,5),(2,3,3,6)]
def contains(ws, sub):
    return not (Counter(sub) - Counter(ws))

live = [ws for ws in combinations_with_replacement(range(1,7),13)
        if not any(contains(ws,b) for b in bad3+bad4)]
print("starting profiles:", len(live), flush=True)

def check(ws, radius, budget):
    # All row-weight vectors inside a Hamming ball, plus all pinned
    # axis vertices. Only count neighbors present in this restriction.
    ds = [prod(w+1 for w in ws[:j]) for j in range(len(ws))]
    verts = {}
    def visit(j, left, idx):
        if j == len(ws):
            verts[idx] = len(verts)+1
        else:
            for a in range(min(left,ws[j])+1):
                visit(j+1,left-a,idx+a*ds[j])
    visit(0,radius,0)
    for w,d in zip(ws,ds):
        for a in range(1,w+1):
            verts.setdefault(a*d,len(verts)+1)
    with Solver(name='g4') as s:
        s.add_clause([-verts[0]])
        for w,d in zip(ws,ds):
            for a in range(1,w+1):
                s.add_clause([verts[a*d]*(1 if a==w else -1)])
        for idx,i in verts.items():
            edges = []
            for w,d in zip(ws,ds):
                a = idx//d % (w+1)
                if a and idx-d in verts:
                    edges.append((a,verts[idx-d]))
                if a<w and idx+d in verts:
                    edges.append((w-a,verts[idx+d]))
            edges.sort(reverse=True)
            for sign,cap in [(1,2),(-1,6)]:
                # Suppress branches whose entire suffix fits the budget.
                suffix = [0]*(len(edges)+1)
                for j in reversed(range(len(edges))):
                    suffix[j] = suffix[j+1]+edges[j][0]
                def emit(start,left,prefix):
                    for j in range(start,len(edges)):
                        if suffix[j] <= left: break
                        w,u = edges[j]
                        q = prefix+[-sign*u]
                        if w>left: s.add_clause(q)
                        else: emit(j+1,left-w,q)
                emit(0,cap,[sign*i])
        s.conf_budget(budget)
        return s.solve_limited(),len(verts)

start = monotonic()
for k in range(5,9):
    covers = {}
    for ws in live:
        for sub in set(combinations(ws,k)):
            covers.setdefault(sub,set()).add(ws)
    active = set(live)
    tally = Counter()
    while active and covers and monotonic()-start < 215:
        sub = max(covers,key=lambda u:len(covers[u]&active)/prod(w+1 for w in u)**0.4)
        hit = covers.pop(sub)&active
        if not hit: break
        for radius in sorted({min(4,sum(sub)),min(7,sum(sub)),min(11,sum(sub))}):
            ans,n = check(sub,radius,12000)
            tally[(radius,str(ans))] += 1
            if ans is False:
                active -= hit
                print("UNSAT",sub,"radius",radius,"vertices",n,
                      "eliminates",len(hit),"left",len(active),flush=True)
                break
            if ans is None or monotonic()-start >= 215: break
    live = sorted(active)
    print("k",k,"solver outcomes",dict(tally),"remaining",len(live),flush=True)
    if not live or monotonic()-start >= 215: break
print("survivors (counts by width):",
      [tuple(ws.count(w) for w in range(1,7)) for ws in live],flush=True)
```
