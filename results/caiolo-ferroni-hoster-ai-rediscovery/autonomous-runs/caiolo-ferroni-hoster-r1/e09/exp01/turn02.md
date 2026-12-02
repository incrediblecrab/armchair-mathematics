```python
from math import comb, gcd
from functools import cache
from time import monotonic

# Try to certify *all* ground-set sizes, not just sampled sizes.
# For s=r-1, T=C(n,s), good=#s-subsets with fewer than k elements in H,
# the scaled simplex vertex is T*G_single - good*G_uniform.
# Its total degree in h=|H| and o=n-h is <=2s. Expand exactly in
# C(h-k-1,i) C(o-(r-k),j), by triangular-grid forward differences.
R, bits = 24, 448
Q = 1 << bits
mask = Q-1

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def bracket(d):
    return sum((-Q)**i*C(d-i,i) for i in range(d//2+1))

V = [0]+[(-1)**(d+1)*bracket(d) for d in range(1,R+1)]
W = [0]+[(-1)**(d+1)*bracket(d-1) for d in range(1,R+1)]
B = [1]
for d in range(1,R+1):
    B.append(sum(C(d,i)*B[i]*V[d-i] for i in range(d)))

@cache
def full(k,h,b):
    s = k+b
    v = sum(C(b,j)*full(k,h,j)*V[b-j] for j in range(b))
    for j in range(s):
        cnt = sum(C(h,a)*C(b,j-a) for a in range(max(0,j-b),min(k-1,j)+1))
        v += cnt*B[j]*V[s-j]
    return v

def unpack(z,m):
    p = []
    for _ in range(m+1):
        a = z & mask
        if a >= Q//2: a -= Q
        z = (z-a) >> bits
        p.append(a)
    assert z == 0
    return tuple(p)

def diffs(v):
    while v:
        yield v[0]
        v = [y-x for x,y in zip(v,v[1:])]

def get_polys(r):
    s, m = r-1,(r-1)//2
    D = 2*s
    # Each gamma coefficient counts a subset of maximal chains (Thm 4.9);
    # a chain is determined by its r ordered labels. Forward difference
    # multiplies an absolute bound by at most 2^D. This rules out digit carries.
    nmax = r+1+D
    assert 2**(D+1)*nmax**(s+r) < Q//2
    K = [B[j]*W[r-j] for j in range(r)]
    U = {n:sum(C(n,j)*K[j] for j in range(r)) for n in range(r,nmax+1)}
    polys = set()
    anchors = set()
    stats = [0,0]
    def collect(z,anchor):
        if not z:
            assert not anchor
            return
        stats[0] += 1
        p = unpack(z,m)
        g = gcd(*p)
        p = tuple(a//g for a in p)
        polys.add(p)
        if anchor: anchors.add(p)
        if p[0]<0 or p[-1]<0:
            stats[1]+=1

    for j,z in enumerate(diffs([U[r+i] for i in range(s+1)])):
        collect(z,j==0)
    for k in range(1,r):
        columns = [[] for _ in range(D+1)]
        for i in range(D+1):
            h = k+1+i
            coef = [sum(C(h,a)*K[b+a] for a in range(min(k-1,s-b)+1))
                    for b in range(s+1)]
            for b in range(s-k+1):
                coef[b] += full(k,h,b)*W[r-k-b]
            row = []
            for j in range(D-i+1):
                o = r-k+j
                n = h+o
                T = C(n,s)
                good = sum(C(h,a)*C(o,s-a) for a in range(k))
                single = sum(C(o,b)*coef[b] for b in range(min(o,s)+1))
                row.append(T*single-good*U[n])
            for j,z in enumerate(diffs(row)):
                columns[j].append(z)
        for j,col in enumerate(columns):
            for i,z in enumerate(diffs(col)):
                collect(z,i==j==0)
    return polys,anchors,stats

def ev(p,a,b):
    v = p[-1]
    bp = 1
    for c in reversed(p[:-1]):
        bp *= b
        v = c*bp-a*v
    return v

def separates(polys,anchors,r):
    m = (r-1)//2
    if not all(p[0]>=0 and p[-1]>=0 for p in polys): return None
    if not all(p[0]>0 and p[-1]>0 for p in anchors): return None
    # Screening subset only accelerates rejection. Success always checks all.
    order = sorted(polys)
    early = list(anchors)+order[::max(1,len(order)//100)]
    ans=[]
    for e in range(-r-3,7):
        for j in range(64,128):
            a,b = j<<max(e,0),64<<max(-e,0)
            g=gcd(a,b); a//=g; b//=g
            sg=(-1)**(len(ans)+1)
            if (all(sg*ev(p,a,b)>=0 for p in early) and
                all(sg*ev(p,a,b)>0 for p in anchors) and
                all(sg*ev(p,a,b)>=0 for p in order)):
                ans.append((a,b))
                if len(ans)==m-1: return ans
    return ("partial",ans)

for r in range(9,25):
    start=monotonic()
    P,A,N=get_polys(r)
    ans=separates(P,A,r)
    print("r",r,"nonzero Newton terms",N[0],"distinct primitive",len(P),
          "negative endpoint terms",N[1],"all-n separators",ans,
          "seconds",round(monotonic()-start,2),flush=True)
```
