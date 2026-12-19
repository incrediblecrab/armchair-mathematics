```python
from math import factorial
from fractions import Fraction as F
from collections import defaultdict

def top(p):
    return (p[0]+1,)+p[1:] if p else (1,)

def grow(row):
    nxt = defaultdict(int)
    for p, f in row.items():
        nxt[top(p)] += f
        if p:
            for i in range(1,len(p)):
                if p[i-1] > p[i]:
                    nxt[p[:i]+(p[i]+1,)+p[i+1:]] += f
            nxt[p+(1,)] += f
    return nxt

# Disintegrate the DU boundary by the lower-width shape mu. With
# x_mu=f^{top(mu)}/f^mu-1, b=g/H, p=q/H, its summand divided
# by H*(f^mu)^2 is d(x)=s+1+b-p+(2*b-p)*x-x*x.
# Also test replacing d(x) by its secant before averaging.
N = 44
row = {():1}
stats = defaultdict(lambda: [0,0,0])
first = {}
fails = defaultdict(list)

def record(label,z,s,k,extra=()):
    stats[label][1+(z>0)-(z<0)] += 1
    if z<0:
        fails[label].append((s,k))
        if label not in first:
            first[label]=(s,k,z,extra)

for s in range(1,N+1):
    row = grow(row)
    nxt = grow(row)
    groups = defaultdict(list)
    for mu, f in row.items():
        y = nxt[top(mu)] - f
        groups[mu[0]].append((mu,f,y))
    def sums(group):
        return (sum(f*f for _,f,y in group),
                sum(f*y for _,f,y in group),
                sum(y*y for _,f,y in group))
    blocks = {k:sums(group) for k,group in groups.items()}
    assert sum(a[0] for a in blocks.values()) == factorial(s)
    for k in range(2,s+1):
        H,g,_ = blocks[k]
        L,q,Y = blocks[k-1]
        a = (s+1)*H+g-q
        b = 2*g-q
        boundary = a*L + b*q - H*Y
        record("DU boundary",boundary,s,k)
        lower = groups[k-1]
        imin = min(lower,key=lambda z:F(z[2],z[1]))
        imax = max(lower,key=lambda z:F(z[2],z[1]))
        lo,hi = F(imin[2],imin[1]), F(imax[2],imax[1])
        def d(x):
            return a + b*x-H*x*x
        record("all lower shapes",min(d(lo),d(hi)),s,k,
               (imin[0],imax[0],lo,hi,d(lo),d(hi),boundary))
        record("secant bound",a*L+b*q-H*((lo+hi)*q-lo*hi*L),s,k,
               (lo,hi,boundary))
        # Disintegrate instead over upper-width nu using A*Bw on nu:
        # (A*Bw)_nu / f^nu = s f^{nu-e1}/f^nu - 1 if e1 is removable.
        partials = []
        prev = prevrow
        for nu,f,y in groups[k]:
            if len(nu)==1 or nu[0]>nu[1]:
                parent=(k-1,)+nu[1:]
                c=s*prev[parent]-f
            else:
                c=0
            piece = f*(f*((s+1)*L-Y)+y*(L+2*q)-c*(L+q))
            partials.append((piece,nu))
        assert sum(z[0] for z in partials)==boundary
        record("all upper shapes",min(partials)[0],s,k,min(partials)[1])
    prevrow = row
print("2 <= k <= s <=",N,"; counts (negative,zero,positive)")
for label,z in stats.items():
    print(label,z,"first negative",first.get(label))
    neg=fails[label]
    if neg:
        print("negative widths at last size:",[k for s,k in neg if s==N])
```
