```python
from itertools import accumulate
from collections import Counter, defaultdict

n = 6
pts = [(i,j) for j in range(7) for i in range(7-j)]
idx = {p:k for k,p in enumerate(pts)}
inside = [idx[i,j] for i,j in pts if i*j and i+j < n]
rh = []
for i,j in pts:
    for (a,b),(c,d) in [((1,0),(0,1)), ((0,1),(-1,1)), ((-1,1),(-1,0))]:
        q = ((i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d))
        if all(p in idx for p in q):
            rh.append(tuple(idx[p] for p in q))
assert (len(inside),len(rh)) == (10,45)

def parts(t,s,v,w):
    return ((2*t+1,2*t,t+1,t,1,0),
            (8*s+3+v+w,4*s+1,3*s,2*s,s,0),
            (2*t+4*s+2,2*t+4*s+1,t+3*s+1+v,t+3*s+1,2*s+1+w,2*s+1))

def hives(par, M=1, cap=None):
    L,U,N = [list(accumulate((M*x for x in row),initial=0)) for row in par]
    assert L[-1]+U[-1] == N[-1]
    # The i-direction increments interlace the bottom-side increments.
    lo = [N[j]+L[i+j]-L[j] for i,j in pts]
    hi = [N[j]+L[i] for i,j in pts]
    for j in range(7):
        k = idx[6-j,j]
        x = L[6]+U[j]
        if not lo[k] <= x <= hi[k]:
            return []
        lo[k] = hi[k] = x
    out = []
    def visit(l,h):
        while True:
            changed = False
            for a,b,c,d in rh:
                slack = h[a]+h[b]-l[c]-l[d]
                if slack < 0:
                    return
                for k in (a,b):
                    x = h[k]-slack
                    if x > l[k]:
                        l[k] = x
                        changed = True
                for k in (c,d):
                    x = l[k]+slack
                    if x < h[k]:
                        h[k] = x
                        changed = True
            if not changed:
                break
        k = min((k for k in inside if l[k]<h[k]),
                key=lambda k:h[k]-l[k],default=None)
        if k is None:
            out.append(tuple(l[k] for k in inside))
            return
        for x in range(l[k],h[k]+1):
            ll,hh = l.copy(),h.copy()
            ll[k] = hh[k] = x
            visit(ll,hh)
            if cap is not None and len(out)>=cap:
                return
    visit(lo,hi)
    return out

control = parts(2,0,0,0)
print("interior order", [pts[k] for k in inside])
print("control", control, hives(control), [len(hives(control,m)) for m in range(1,6)])
hist = Counter()
hits = defaultdict(list)
samples = {}
for t in range(1,13):
    for s in range(5):
        for v in range(t+s+1):
            for w in range(t+s+1):
                p = parts(t,s,v,w)
                H = hives(p,cap=4)
                hist[s,len(H)] += 1
                if len(H)==3:
                    a,b,c = H
                    u = [y-x for x,y in zip(a,b)]
                    z = [y-x for x,y in zip(a,c)]
                    rank = 1+int(any(u[i]*z[j]!=u[j]*z[i]
                                     for i in range(10) for j in range(i)))
                    m2 = len(hives(p,2,7))
                    hits[t,s].append((v,w,rank,m2))
                    samples.setdefault((s,rank,m2),(t,s,v,w,H))
print("base census by s; columns 0,1,2,3,>=4")
for s in range(5):
    print(s,[hist[s,k] for k in range(5)])
print("base-three classes (affine rank, count at M=2 capped at 7)",
      Counter((r,m) for vals in hits.values() for _,_,r,m in vals))
for (t,s),vals in sorted(hits.items()):
    print("hits",t,s,len(vals),"first/last (v,w)",vals[0][:2],vals[-1][:2],
          "w ranges by v" if t in (4,8,12) else "",
          [(v,min(ws),max(ws),len(ws)) for v in sorted({x[0] for x in vals})
           if (ws:=[x[1] for x in vals if x[0]==v])] if t in (4,8,12) else "")
print("representatives",samples)
```
