```python
from functools import cache
from itertools import accumulate
from collections import Counter
from math import factorial, prod

# Independently verify the longest-delay example, using only (1.1), (2.1)
# and the ordinary Schur character table. No matchings or finite CT weight.
mu, target = (7,5,3,2,2), (4,4,4,4,2,1)
n = sum(mu)
def parts(s, cap):
    if s == 0:
        yield ()
    for a in range(min(s,cap),0,-1):
        for tail in parts(s-a,a):
            yield (a,)+tail

rho = list(parts(n,n))
cut = list(accumulate(mu+(0,)*n))
shapes = [v for v in rho if all(a<=b for a,b in zip(accumulate(v),cut))]
im, it = shapes.index(mu), shapes.index(target)
N = factorial(n)
def class_size(v):
    return N//prod(k**a*factorial(a) for k,a in Counter(v).items())

@cache
def chi(mask, v):
    if not v:
        return int(mask == (1<<n)-1)
    k = v[0]
    movable = mask & ~(mask<<k) & (-1<<k)
    s = 0
    while movable:
        src = movable & -movable
        movable -= src
        dst = src>>k
        height = (mask & (src-2*dst)).bit_count()
        a = chi(mask^src^dst,v[1:])
        s += -a if height%2 else a
    return s

rows, cols = [], [[] for _ in rho]
sizes = list(map(class_size,rho))
for i,v in enumerate(shapes):
    mask = sum(1<<(a+n-j-1) for j,a in enumerate(v+(0,)*(n-len(v))))
    row = []
    for j,u in enumerate(rho):
        a = chi(mask,u)
        if a:
            row.append((j,a))
            cols[j].append((i,a))
    assert sum(sizes[j]*a*a for j,a in row)==N
    rows.append(row)
chi.cache_clear()

L = [1]
for i,a in enumerate(mu):
    for j in range(1,a+1):
        h = a-j+2*(1+sum(b>=j for b in mu[i+1:]))
        L = [sum(L[max(0,d-h+1):d+1]) for d in range(len(L)+h-1)]
H = len(L)-1
weights = []
for v in rho:
    w = [1]+[0]*H
    for a in v:
        for d in range(a,H+1):
            w[d] -= w[d-a]
    weights.append(w)

# G(q) = chi diag(w_rho(q)/z_rho) chi^T is the Schur Gram matrix.
# G(0)=I, so at each new degree orthogonality fixes the lower rows
# without a matrix inverse. The leading Schur coordinate is L by (1.1).
hist = [[] for _ in rho]
coeffs = [[] for _ in shapes]
for d in range(H+1):
    tail = [sizes[j]*sum(x*y for x,y in zip(reversed(h),w[1:d+1]))
            for j,(h,w) in enumerate(zip(hist,weights))]
    f = []
    for i,row in enumerate(rows):
        if i==im:
            f.append(L[d])
        else:
            c,rem = divmod(-sum(a*tail[j] for j,a in row),N)
            assert rem == 0
            f.append(c)
        coeffs[i].append(f[-1])
    for h,col in zip(hist,cols):
        h.append(sum(a*f[i] for i,a in col))

p = coeffs[it]
assert p == p[::-1] and p[0:8]==[0,0,0,0,1,18,165,1032]
assert H==105 and p[52]==143471539350
nonzero = [u for u in coeffs if any(u)]
print("direct Gram: mu, H, dominated, nonzero, negative digits:",
      mu,H,len(shapes),len(nonzero),sum(c<0 for u in coeffs for c in u))
print("target:",target,"first eight from degree 4:",p[4:12],
      "central pair:",p[52:54],"value at 1:",sum(p))

# Express the independently computed certificate compactly by exact division.
v = next(i for i,c in enumerate(p) if c)
rest = p[v:len(p)-v]
factors = []
for h in range(len(rest),1,-1):
    while len(rest)>=h:
        a = rest[:]
        q = [0]*(len(a)-h+1)
        for i in reversed(range(len(q))):
            q[i]=a[i+h-1]
            if q[i]:
                for j in range(i,i+h):
                    a[j]-=q[i]
        if any(a):
            break
        rest = q
        factors.append(h)
check = [0]*v+rest
for h in factors:
    check = [sum(check[max(0,d-h+1):d+1]) for d in range(len(check)+h-1)]
assert check+[0]*v == p
print("exact factorization: q shift",v,"q-integer multiplicities",
      sorted(Counter(factors).items()),"residual (ascending):",rest)
```
