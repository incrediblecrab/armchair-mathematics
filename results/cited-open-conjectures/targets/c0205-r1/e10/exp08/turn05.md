```python
from itertools import combinations
from collections import Counter, deque
from functools import reduce
from operator import xor
from hashlib import sha256
import numpy as np

rows = [74,137,266,37,42,14,3600,12545,13316,2136,2640,9376,549,4496]
E = [(u,v) for u,r in enumerate(rows) for v in range(14) if r >> v & 1]
H = [i for i,(u,v) in enumerate(E)
     if rows[u].bit_count()>3 and sum(r>>v & 1 for r in rows)>3]
idx = {e:i for i,e in enumerate(E)}
adj = [[(v,i) for i,(a,v) in enumerate(E) if a==u] for u in range(14)]
parent = list(range(14))
def root(u):
    while parent[u]!=u:
        u=parent[u]
    return u

tree, chords = [], []
for i,(u,v) in enumerate(E):
    a,b=root(u),root(v)
    if a==b:
        chords.append(i)
    else:
        tree.append(i)
        parent[a]=b
assert len(chords)==37
edgebit = [0]*len(E)
for j,i in enumerate(chords):
    edgebit[i]=1<<j
tg = [[] for _ in rows]
for i in tree:
    u,v=E[i]
    tg[u].append((v,i))
    tg[v].append((u,i))
path={0:0}
q=[0]
for u in q:
    for v,i in tg[u]:
        if v not in path:
            path[v]=path[u]^(1<<i)
            q.append(v)
unit=[0]*len(E)
for i in chords:
    u,v=E[i]
    cycle=path[u]^path[v]^(1<<i)
    for j in range(len(E)):
        if cycle>>j&1:
            unit[j]|=edgebit[i]

def span(edges):
    piv={}
    for i in edges:
        z=unit[i]
        while z:
            p=z.bit_length()-1
            if p not in piv:
                piv[p]=z
                break
            z^=piv[p]
    s=[0]
    for v in piv.values():
        s += [x^v for x in s]
    return s

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

tests={n:[sum(1<<j for j in t) for k in (0,1,2) for t in combinations(range(n),k)]
       for n in (14,28)}
def reach(g,seed,live):
    seen=todo=seed
    while todo:
        b=todo&-todo
        todo^=b
        z=g[b.bit_length()-1]&live&~seen
        todo|=z
        seen|=z
    return seen

def connected_count(g):
    n=len(g)
    rev=[0]*n
    for u,r in enumerate(g):
        for v in bits(r):
            rev[v]|=1<<u
    ok=0
    for s in tests[n]:
        live=((1<<n)-1)^s
        b=live&-live
        ok+=reach(g,b,live)==live and reach(rev,b,live)==live
    return ok

def witnesses(g,s):
    out=[]
    for i in H:
        u,v=E[i]
        w=v+14*bool(edgebit[i]&s)
        assert g[u]>>w&1
        g[u]^=1<<w
        sep=next((tuple(bits(t)) for t in tests[28] if not t&((1<<u)|(1<<w))
                  and not reach(g,1<<u,((1<<28)-1)^t)>>w&1),None)
        g[u]^=1<<w
        if sep is not None:
            out.append((u,w,sep))
    return out

def lift(s):
    g=[0]*28
    for i,(u,v) in enumerate(E):
        f=bool(edgebit[i]&s)
        for t in (0,1):
            g[u+14*t]|=1<<(v+14*(t^f))
    return g

# Independent necessary condition using only one base-removable arc.
# If the restriction to D-e-P is unbalanced for every projection pair P,
# its double cover is strong for every P. Every surviving copy over P
# attaches both ways by minimum semidegree 3 in D-e. Thus even deleting
# BOTH copies of e preserves strong 3-connectivity.
e=idx[6,4]
g=rows[:]
g[6]^=1<<4
assert connected_count(g)==106
possible=set()
for a,b in combinations(range(14),2):
    possible.update(span(i for i,(u,v) in enumerate(E)
                         if i==e or u in (a,b) or v in (a,b)))
print("37-bit signings excluded by projected core alone; remaining:",
      (1<<37)-len(possible), len(possible))

# Bit j of a Python integer represents the jth still-live signing.
# Three disjoint base bypasses with relative parity zero suffice.
def prune(values,i):
    u,v=E[i]
    arr=np.array(values,dtype=np.uint64)
    full=(1<<len(arr))-1
    coords=[int.from_bytes(np.packbits(((arr>>j)&1).astype(np.uint8),
                                       bitorder='little').tobytes(),'little')
            for j in range(37)]
    queue=deque([(u,1<<u,edgebit[i])])
    paths=[]
    while queue and len(paths)<160:
        a,vis,p=queue.popleft()
        for b,j in adj[a]:
            if j==i or vis>>b&1:
                continue
            z=p^edgebit[j]
            if b==v:
                agree=full^reduce(xor,(coords[k] for k in bits(z)),0)
                paths.append((vis^(1<<u),agree))
            elif vis.bit_count()<7:
                queue.append((b,vis|(1<<b),z))
    live=full
    for j,(a,x) in enumerate(paths):
        if not live:
            break
        for k in range(j):
            b,y=paths[k]
            if a&b or not live&x&y:
                continue
            p=live&x&y
            for l in range(k):
                c,z=paths[l]
                if not (a|b)&c:
                    live &= ~(p&z)
                    p &= live
                    if not p:
                        break
    keep=np.unpackbits(np.frombuffer(live.to_bytes((len(arr)+7)//8,'little'),
                                     dtype=np.uint8),bitorder='little')[:len(arr)]
    return arr[keep!=0].tolist()

values=sorted(possible)
del possible
for i in H:
    if not values:
        break
    before=len(values)
    values=prune(values,i)
    print("parity filter",E[i],"rejected",before-len(values),"remaining",len(values))
remaining=Counter()
for s in values:
    g=lift(s)
    n=connected_count(g)
    remaining["not strong" if n!=407 else len(witnesses(g,s))]+=1
print("exact direct classifications of parity survivors:",dict(remaining))

# Recover and check EVERY signing at the previous extremal threshold.
stars=[set(i for i,e in enumerate(E) if e[k]==v) for k in (0,1) for v in range(14)]
pairs=[a|b for a,b in combinations(stars,2)]
spans=[span(p) for p in pairs]
bad=set().union(*map(set,spans))
freq=Counter()
for i in H:
    if E[i]==(9,3):
        continue
    cs=set()
    for p,sp in zip(pairs,spans):
        if i not in p:
            cs.update(x^unit[i] for x in sp)
    freq.update(cs-bad)
top=sorted(s for s,n in freq.items() if n==max(freq.values())) if not freq else None
if freq:
    mx=max(freq.values())
    top=sorted(s for s,n in freq.items() if n==mx)
hist=Counter()
attainers=[]
for s in top:
    g=lift(s)
    assert connected_count(g)==407
    w=witnesses(g,s)
    hist[len(w)]+=1
    if len(w)==4:
        attainers.append((s,w))
print("all top-class lifts, counts from 407 deletion sets and 11 single-arc tests:",sorted(hist.items()))
if attainers:
    s,w=attainers[0]
    print("smallest attaining chord mask, crossed arcs, lifted witnesses:",
          s,[E[i] for i in chords if s&edgebit[i]],w)
    print("SHA256 of increasing attaining masks as decimal lines:",
          sha256(''.join(f'{a}\n' for a,_ in attainers).encode()).hexdigest())
```
