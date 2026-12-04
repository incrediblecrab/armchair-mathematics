```python
from pathlib import Path
from tempfile import mkdtemp
import sys
work = Path(mkdtemp(prefix="fano8_"))
(work/"model.py").write_text(r'''
from itertools import combinations, permutations, product
from collections import Counter, defaultdict, deque

E=255
def mask(*xs): return sum(1<<(i-1) for i in xs)
def label(s): return ''.join(str(i) for i in range(1,9) if s>>(i-1)&1)
fano={mask(i,j,i^j) for i,j in combinations(range(1,8),2)}
rk=[s.bit_count()-3+(2 if (E^s) in fano else min(3,(E^s).bit_count())) for s in range(256)]
cl=[s|sum(1<<j for j in range(8) if not s>>j&1 and rk[s|1<<j]==rk[s]) for s in range(256)]
F=[s for s in range(256) if cl[s]==s]
R=[s for s in F if rk[s]==3]
def sub(x,y): return x&y==x
group=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    p=[(u if i&1 else 0)^(v if i&2 else 0)^(w if i&4 else 0) for i in range(1,8)]+[8]
    group.append([mask(*(p[j] for j in range(8) if s>>j&1)) for s in range(256)])
triples={t for t in combinations(R,3) if all(rk[x|y]==5 for x,y in combinations(t,2))}
left=triples.copy(); reps=[]
while left:
    t=min(left)
    orb={tuple(sorted(g[x] for x in t)) for g in group}
    left-=orb
    anchors=[]
    for A in F:
        X=tuple(A&x for x in t); G=[cl[A|x] for x in t]
        if max(rk[x] for x in X)<=2 and all(g&h==A for g,h in combinations(G,2)):
            anchors.append((A,X))
    if all(min(rk[x] for x in X)==2 for A,X in anchors):
        reps.append((t,len(orb),anchors))
assert len(reps)==19

# Only necessary inequalities here. Complete partitions of B\A into intermediate
# flat differences are tested without making any assumption on unused heights.
rows=set()
intervals=[]
for B in F:
    for A in F:
        if A==B or not sub(A,B): continue
        mid=[G for G in F if G not in (A,B) and sub(A,G) and sub(G,B)]
        intervals.append((A,B,mid))
        # Monotonicity: on [empty,B], element masses are nonnegative.
        rows.add(tuple(sorted(((B,1),(A,-1)))))
        def visit(rem,parts):
            if rem==0:
                rows.add(tuple(sorted([(A,len(parts)-1),(B,1)]+[(s,-1) for s in parts])))
                return
            bit=rem&-rem
            for G in mid:
                d=G^A
                if d&bit and sub(d,rem): visit(rem^d,parts+[G])
        visit(B^A,[])
rows=sorted(rows)
adj=defaultdict(list)
for i,row in enumerate(rows):
    for x,k in row: adj[x].append(i)

def bounds(t,vals,anchors):
    lo=[0]*256; hi=[8]*256
    for s in F:
        if rk[s]<=1: hi[s]=0
    lo[E]=8
    for s,v in zip(t,vals): lo[s]=hi[s]=v
    for A,X in anchors:
        for x in X: lo[x]=max(lo[x],sum(vals)-8)
    q=deque(range(len(rows))); queued=set(q)
    while q:
        i=q.popleft(); queued.discard(i)
        row=rows[i]
        m=sum(k*(hi[x] if k>0 else lo[x]) for x,k in row)
        if m<0: return None
        for x,k in row:
            if k>0:
                v=hi[x]-m//k
                if v<=lo[x]: continue
                lo[x]=v
            else:
                v=lo[x]+m//(-k)
                if v>=hi[x]: continue
                hi[x]=v
            for j in adj[x]:
                if j not in queued: q.append(j); queued.add(j)
    return lo,hi
def profiles(t):
    stabilizers=[g for g in group if {g[x] for x in t}==set(t)]
    for v in product(range(3,6),repeat=3):
        if max(a+b for a,b in combinations(v,2))>8: continue
        d=dict(zip(t,v))
        if v==min(tuple(d[g[x]] for x in t) for g in stabilizers): yield v
''')
sys.path.insert(0,str(work))
from model import *
print("workspace",work,"strict intervals",len(intervals),"necessary inequalities",len(rows),flush=True)
stats=Counter()
for i,(t,n,anchors) in enumerate(reps):
    small=None
    for v in profiles(t):
        dom=bounds(t,v,anchors)
        stats[tuple(sorted(v)),bool(dom)]+=1
        if dom and v==(3,3,3):
            lo,hi=dom
            small=[(sum(lo[x]!=hi[x] for x in F if rk[x]==k),
                    max(hi[x] for x in F if rk[x]==k))
                   for k in (2,3,4)]
    print(i,tuple(map(label,t)),"333: (#free,max upper bound) by rank",small,flush=True)
print("profile/necessary-cut survivors",sorted(stats.items()))
```
