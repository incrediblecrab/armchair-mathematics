```python
from fractions import Fraction
from math import comb, factorial
from itertools import product

def core_kernel(lam, mu):
    m = len(lam)
    mu = tuple(mu) + (0,) * (m-len(mu))
    n = sum(lam)-sum(mu)
    states = []
    def visit(s):
        i = len(s)
        if i == m:
            states.append(s)
            return
        upper = min(lam[i], max(s[-1]-1, 0)) if i else lam[i]
        for j in range(mu[i], upper+1):
            visit(s+(j,))
    visit(())
    ids = {s:i for i,s in enumerate(states)}
    edges = [[] for _ in lam]
    for i,s in enumerate(states):
        for j in range(m):
            k = ids.get(s[:j]+(s[j]+1,)+s[j+1:])
            if k is not None:
                edges[j].append((i,k))
    marked = [i for i,s in enumerate(states) if s[0] == lam[0]]
    f = [0]*len(states)
    g = f.copy()
    f[ids[mu]] = g[ids[lam]] = 1
    old = 0
    vals = []
    for p in range(1,n+2):
        for row in edges:
            for i,k in row:
                f[k] += f[i]
                g[i] -= g[k]
        new = sum(f[i]*g[i] for i in marked)
        vals.append(new-old)
        old = new
    coeff = []
    while vals:
        coeff.append((-1)**len(coeff)*vals[0])
        vals = [b-a for a,b in zip(vals,vals[1:])]
    assert coeff.pop() == 0
    while coeff and coeff[-1] == 0:
        coeff.pop()
    d = len(coeff)-1
    H = [sum(comb(d-j,k-j)*coeff[j] for j in range(k+1)) for k in range(d+1)]
    return len(states),H

def integral(H,v,h):
    d = len(H)-1
    return Fraction(sum(z*factorial(v+k)*factorial(h+d-k) for k,z in enumerate(H)),
                    factorial(v+h+d+1))

# Independent check on the whole hook: construct cells, enumerate downsets by
# adding one legal cell, and apply Z-Id directly. No marked core or beta formula.
def full_shape_check(lam, mu, v, h):
    q = lam[0]+v
    outer = tuple(q-i+(h if i==0 else 0) for i in range(v))+lam
    inner = tuple(q-i-1 for i in range(v))+mu
    assert all(a>b for a,b in zip(outer,outer[1:]))
    assert all(a>b for a,b in zip(inner,inner[1:]))
    def diagram(part):
        return {(i,i+j) for i,L in enumerate(part) for j in range(L)}
    cells = sorted(diagram(outer)-diagram(inner))
    assert len(cells) == sum(lam)-sum(mu)+v+h
    pred = [sum(1<<j for j,(a,b) in enumerate(cells)
                if (a==i and b<k) or (b==k and a<i)) for i,k in cells]
    masks, idx = [0], {0:0}
    edges = [[] for _ in cells]
    for a,S in enumerate(masks):
        for j,P in enumerate(pred):
            bit = 1<<j
            if not S&bit and P&S == P:
                T = S|bit
                if T not in idx:
                    idx[T] = len(masks)
                    masks.append(T)
                edges[j].append((a,idx[T]))
    top = idx[(1<<len(cells))-1]
    row = [int(i==0) for i in range(len(masks))]
    lin = Fraction(0)
    for k in range(1,len(cells)+1):
        nxt = row.copy()
        for edge in edges:
            for a,b in edge:
                nxt[b] += nxt[a]
        row = [b-a for a,b in zip(row,nxt)]
        lin += Fraction((-1)**(k-1)*row[top],k)
    return outer,inner,lin

for r in (2,3,4,5,6,9,10,11,12,13,14):
    lam,mu = (4*r,3*r,2*r,r),(2*r,)
    ideals,H = core_kernel(lam,mu)
    support = [i for i,a in enumerate(H) if a]
    a,b,d = support[0],support[-1],len(H)-1
    print("r",r,"ideals",ideals,"d",d,"support",(a,b),
          "min on support interval",min(H[a:b+1]),"last",H[b],
          "max",max(H), flush=True)
    if r in (4,5):
        print("  H on support",H[a:b+1],flush=True)
    if r in (2,3):
        for v,h in ((2,2),(2,5),(5,2)):
            outer,inner,lin = full_shape_check(lam,mu,v,h)
            assert lin == integral(H,v,h)
            print("  whole-shape check",outer,inner,"linear",lin,flush=True)
    if min(H)<0:
        print("  signed H",H,flush=True)
        break

for k in range(10,15):
    ideals,H = core_kernel(tuple(range(k,0,-1)),())
    print("stair",k,"ideals",ideals,"d",len(H)-1,
          "nonzero H",[(i,z) for i,z in enumerate(H) if z],flush=True)
```
