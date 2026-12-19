```python
from functools import cache
from itertools import combinations
from collections import Counter
from time import monotonic

# Independent exhaustive check, also looking up to two edges ABOVE the
# conjectured host size. No prefix subsumption or deletion-mask propagation.
# A state is (degrees of selected last-bag vertices, nonzero older degrees).
shapes = {(), (1,1), (1,1,2), (1,1,1,1), (1,1,2,2)}
raw = set()
for ds in shapes:
    for c in range(4):
        for j in range(min(c,len(ds))+1):
            for I in combinations(range(len(ds)),j):
                raw.add(((0,)*(c-j)+tuple(ds[i] for i in I),
                         tuple(v for i,v in enumerate(ds) if i not in I)))
states = sorted(raw)
idx = {x:i for i,x in enumerate(states)}
def ok(vals):
    return tuple(sorted(x for x in vals if x)) in shapes

# Every suffix is seen at the cut as one of these contexts, even if it
# includes selected matching vertices. Isolated non-boundary vertices
# contribute a constant to both orders and do not affect compatibility.
def compatible(X,Y):
    a,p = X
    b,q = Y
    return ok(p+q+tuple(v+len(b) for v in a)+tuple(v+len(a) for v in b))
context_masks = [sum(1<<i for i,X in enumerate(states) if compatible(X,Y))
                 for Y in states]
masks = sorted(set(context_masks))
match_idx = [masks.index(context_masks[idx[(),(1,)*(2*j)]]) for j in range(3)]

@cache
def moves(i,b,ex):
    old,p = states[i]
    out = []
    cap = min(abs(b), (3 if ex=='inside' else 2) if b<0 else 3)
    for c in range(cap+1):
        a = [v+c for v in old]
        d = [len(old)+(c-1 if b<0 else 0)]*c
        if ex=='join' and c and old:
            # The input is undeleted, so all selected old-boundary
            # vertices have identical degree.
            assert len(set(old))==1
            a[0] -= 1
            d[0] -= 1
        if ex=='inside' and c>=2:
            d[0] -= 1
            d[1] -= 1
        q = tuple(sorted(p+tuple(v for v in a if v)))
        if ok(tuple(d)+q):
            out.append((idx[tuple(sorted(d)),q],c))
    return out

@cache
def step(D,b,ex=''):
    nxt = {}
    for i,w in D:
        for j,c in moves(i,b,ex):
            nxt[j] = max(nxt.get(j,-1), w+c)
    return tuple(sorted(nxt.items()))

@cache
def values(D):
    return tuple(max(w for i,w in D if M>>i&1) for M in masks)

@cache
def finish(V,h):
    return h+max(j+V[match_idx[j]] for j in range(min(h,2)+1))

alphabet = (1,2,-2,3,-3,-4)
def inc(t,d,b):
    nd = max(0,(b if b>0 else 1)-d)
    return t+abs(b)-nd,nd
def edges(a,b):
    return a*abs(b)+(b*(b+1)//2 if b<0 else 0)

# Gap <=2 implies t_total^2-8 <= 2e <= 18*t_total after reduction.
@cache
def future(t,d,prev,u4):
    v = 8-t*t+int(t==0)
    for b in alphabet:
        if u4 and b==-4: continue
        nt,nd = inc(t,d,b)
        if nt<=18:
            v = max(v,2*edges(prev,b)+future(nt,nd,abs(b),u4 or b==-4))
    return v

stats = Counter()
stops = Counter()
accepted = Counter()
examples = {}
end = monotonic()+245
class Deadline(Exception): pass
class Hit(Exception): pass

def dfs(w,N,E,t,d,u4,D,defects):
    stats['visited'] += 1
    if stats['visited']%1024==0 and monotonic()>end: raise Deadline
    V = values(D)
    DV = [values(X) for X in defects]
    prev = abs(w[-1]) if w else 0
    if w:
        for h in range(19-t):
            r = finish(V,h)
            n = N+2*h
            s = r-3
            m = n-s
            if s<4 or m<5 or m%2!=1: continue
            gap = (m*m-2*m-3)//2-E-h
            if gap>2: continue
            g = 'strict' if gap<0 else str(gap)
            stops[g] += 1
            if h and 2+finish(V,h-1)!=r+1: continue
            if any(finish(X,h)!=r+1 for X in DV): continue
            accepted[g] += 1
            key = g,'isolates' if len(w)==1 and w[0]>0 else 'no isolates'
            data = (n,s,m,w,h,r,E+h,n*(n-1)//2-E-h)
            if key not in examples or data<examples[key]:
                examples[key] = data
            if gap<0:
                print('HIT',data,flush=True)
                raise Hit
    for b in alphabet:
        if u4 and b==-4: continue
        nt,nd = inc(t,d,b)
        if nt>18: continue
        ne = E+edges(prev,b)
        uu = u4 or b==-4
        if 2*ne+future(nt,nd,abs(b),uu)<0:
            stats['density prune'] += 1
            continue
        U = step(D,b)
        ys = {step(X,b) for X in defects}
        if w: ys.add(step(D,b,'join'))
        if b<0: ys.add(step(D,b,'inside'))
        base = values(U)
        if any(all(x<=y for x,y in zip(values(Y),base)) for Y in ys):
            stats['some edge cannot gain for any suffix'] += 1
            continue
        dfs(w+(b,),N+abs(b),ne,nt,nd,uu,U,ys)

try:
    dfs((),0,0,0,0,False,((idx[(),()],0),),())
    status='COMPLETE'
except Deadline:
    status='PARTIAL'
except Hit:
    status='HIT'
print(status,'degree states',len(states),'cut tests',len(masks),dict(stats))
print('ordered reduced stops after pruning by host-minus-conjecture gap:',dict(stops))
print('saturated stops by gap:',dict(accepted))
print('representatives (n,s,m,signed bags,h,R,eF,eG):',examples)
```
