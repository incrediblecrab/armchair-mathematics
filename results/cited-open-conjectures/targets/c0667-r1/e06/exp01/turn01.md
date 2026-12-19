```python
from fractions import Fraction as F
from functools import lru_cache

# Parent indices precede children; w[i] is the squared edge weight to parent[i].
# Test positive definiteness of (X/B)I-A by exact leaf elimination.
def above(tree, X, B):
    par, w = tree
    det = [X] * len(par)
    minor = [1] * len(par)
    B2 = B*B
    for i in range(len(par)-1, -1, -1):
        if det[i] <= 0:
            return False
        j = par[i]
        if j >= 0:
            det[j] = det[j]*det[i] - B2*w[i]*minor[j]*minor[i]
            minor[j] *= det[i]
    return True

def top_interval(trees, bits, upper):
    B = 1 << bits
    lo, hi = 0, upper*B
    assert all(above(T, hi, B) for T in trees)
    while hi-lo > 1:
        x = (lo+hi)//2
        if all(above(T, x, B) for T in trees):
            hi = x
        else:
            lo = x
    return F(lo,B), F(hi,B)

def comet_gap(h,k,bits):
    d = h-1-k
    par = [-1] + list(range(d))
    w = [0] + [1]*d
    if k:
        par.append(0)
        w.append(k)
    a,b = top_interval([(par,w)],bits,h+2)
    c,e = top_interval([(par+[d],w+[2])],bits,h+2)
    return c-b,e-a

# Orient the path from the maximum p=0 to the attachment a=d.
# After relocation, q-t ordinary vertices have parent p. The t exceptional
# vertices form a forest attached to vertices of the path other than p or to
# those ordinary children. In taking a radius upper bound, all forest
# components can be moved to ONE such host with largest Perron coordinate:
# their internal edges stay fixed and the Rayleigh numerator cannot decrease.
def compressed(h,d,t):
    q = h-1-d
    base = [-1] + list(range(d)) + [0]*(q-t)
    hosts = list(range(1,d+1)) + ([d+1] if q>t else [])
    out = set()
    def grow(par,host,remaining):
        if not remaining:
            out.add(tuple(par))
        else:
            for j in [host]+list(range(len(base),len(par))):
                grow(par+[j],host,remaining-1)
    for host in hosts:
        grow(base,host,t)
    return [(v,(0,)+(1,)*(h-1)) for v in out]

@lru_cache(None)
def radius_upper(h,d,t):
    trees = compressed(h,d,t)
    assert trees
    return max(F(2),top_interval(trees,24,h+1)[1])

def rejects(d,s,R,U):
    S = [F(1)]
    if d:
        S.append(R)
    for _ in range(2,d+1):
        S.append(R*S[-1]-S[-2])
    return U*(R+U)*(s*S[d]**2+sum(S[i]**2 for i in range(d,-1,-2))) < 1

for h in (15,16):
    gaps = [comet_gap(h,k,80) for k in range(h)]
    k = min(range(h),key=lambda j:gaps[j][1])
    assert gaps[k][1] < min(g[0] for j,g in enumerate(gaps) if j!=k)
    U = gaps[k][1]
    open2, open3 = [], []
    tested = 0
    for d in range(h):
        q = h-1-d
        for s in range(1,q+1):
            if d==0 and s==q:
                continue
            tested += 1
            if not rejects(d,s,radius_upper(h,d,min(s,2)),U):
                open2.append((d,s))
                if not rejects(d,s,radius_upper(h,d,min(s,3)),U):
                    open3.append((d,s))
    print("h,n,k,2^80 gap interval:",h,2*h+1,k,
          tuple(int(x*(1<<80)) for x in gaps[k]))
    print("positive-s buckets tested:",tested)
    print("surviving two retained edges (d,s):",open2)
    print("surviving three retained edges (d,s):",open3)
```
