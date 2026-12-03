```python
from pathlib import Path
import sys
work=Path("/home/runner/work/_temp/w/spoke14-wa6rlp3l")
(work/"tables.py").write_text(r'''
from spokes import *
from itertools import permutations

@lru_cache(None)
def cores(s,j):
    n=(10,13)[s]
    faces=[tuple(int(z,16) for z in f) for f in F[s]]
    marks=[f for k,f in enumerate(faces) if (F[s][k] not in EX[s])^(k==j)]
    raw=[set() for _ in range(n)]; neq=[set() for _ in range(n)]
    for f in faces:
        for u,v in combinations(f,2): raw[u].add(v); raw[v].add(u)
    for f in marks:
        for u,v in combinations(f,2): neq[u].add(v); neq[v].add(u)
    order=[]
    while len(order)<n:
        v=max(set(range(n))-set(order),key=lambda v:(len(neq[v]&set(order)),len(neq[v]),-v))
        order.append(v)
    earlier=[[u for u in order[:i] if u in neq[v]] for i,v in enumerate(order)]
    col=[-1]*n; out=[]
    def visit(i,k):
        if i<n:
            v=order[i]
            bad={col[u] for u in earlier[i]}
            for c in range(min(k+1,4)):
                if c not in bad:
                    col[v]=c; visit(i+1,max(k,c+1))
        else:
            masks=[sum(1<<c for c in {col[u] for u in ns}) for ns in raw]
            # For a rainbow marked face the missing color is simultaneously optimal
            # at all three corners. Before saturation the masks here are literal.
            for f in marks:
                bit=15^sum(1<<col[v] for v in f)
                for v in f: masks[v]|=bit
            deficient=sum(1<<v for v in range(n)
                          if masks[v].bit_count()<min(3,len(raw[v])+sum(v in f for f in marks)))
            out.append((bytes(col),bytes(masks),deficient))
    visit(0,0)
    return out

# A half-profile is bytes(word), bytes(saturated neighbor masks), hub first.
# Keep literal masks in cores(); saturation is exact for every union threshold <=3.
PERMS=list(permutations(range(4)))
PM={p:bytes([sum(1<<p[c] for c in range(4) if (z>>c)&1) for z in range(16)]+[0]*240)
    for p in PERMS}
PC={p:bytes(list(p)+[0]*252) for p in PERMS}
SAT=bytes([15 if z.bit_count()>=3 else z for z in range(16)]+[0]*240)
@lru_cache(None)
def table(t):
    s,_,h,_,_,j=t
    p,q,*_=tile(t); seammask=sum(1<<v for v in set(p+q))
    base=set()
    for col,mask,d in cores(s,j):
        if d&~seammask: continue
        base.add((bytes(col[v] for v in p),bytes(mask[v] for v in p).translate(SAT),
                  bytes(col[v] for v in q),bytes(mask[v] for v in q).translate(SAT)))
    rows=set()
    for a,b,c,d in base:
        for perm in PERMS:
            if perm[a[0]]: continue
            rows.add(((a.translate(PC[perm]),b.translate(PM[perm])),
                      (c.translate(PC[perm]),d.translate(PM[perm]))))
    return frozenset(rows)
def chords(t,which):
    p,q,_,adj=tile(t); w=(p,q)[which]
    return frozenset((i,j) for i in range(len(w)) for j in range(i+2,len(w)) if w[j] in adj[w[i]])
@lru_cache(None)
def compatible(t,u):
    return len(tile(t)[1])==len(tile(u)[0]) and not (chords(t,1)&chords(u,0))
def variants(ts):
    return tuple(t[:-1]+(j,) for t in ts for j in range(-1,len(F[t[0]])))
''')
sys.path.insert(0,str(work))
from tables import *
for s in range(2):
    print("orbit counts, unchanged then one toggle in face order",s,
          [len(cores(s,j)) for j in range(-1,len(F[s]))],flush=True)
for a,b in [(3,3),(3,4),(4,3)]:
    base=types(a,b); V=variants(base)
    print("base",a,b,[(name(t),len(table(t)),len(set(x for x,y in table(t))),
                        len(set(y for x,y in table(t)))) for t in base],flush=True)
    for ts in (base,V):
        rel=[table(t) for t in ts]
        left=set(x for r in rel for x,y in r); right=set(y for r in rel for x,y in r)
        print("table summary",a,b,len(ts),"max rows",max(map(len,rel)),
              "distinct half-states",len(left),len(right),
              "uncovered hub possible",sum(any(x[1][0]!=15 for x,y in r) for r in rel),
              flush=True)
for lengths in [(3,3,3),(3,4,3,4)]:
    opts=[types(a,b) for a,b in zip(lengths,lengths[1:]+lengths[:1])]
    for ts in product(*opts):
        assert all(compatible(t,u) for t,u in zip(ts,ts[1:]+ts[:1]))==(build(ts) is not None)
print("Local chord compatibility agrees with every quotient checked in turn 1.")
```
