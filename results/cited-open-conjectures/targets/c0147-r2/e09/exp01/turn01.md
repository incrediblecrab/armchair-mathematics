```python
from functools import cache
from itertools import accumulate
from math import comb, factorial, prod
from collections import Counter

n, K = 12, 18

def partitions(s, cap):
    if not s:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for tail in partitions(s-a, a):
            yield (a,) + tail

def cells(mu):
    return [(w-j, 1+sum(v >= j for v in mu[i+1:]))
            for i,w in enumerate(mu) for j in range(1,w+1)]

def bounds(mu):
    c = cells(mu)
    return sum(a for a,l in c), sum(l for a,l in c)

def below(lam, mu):
    return all(sum(lam[:i]) <= sum(mu[:i]) for i in range(1,n+1))

parts = sorted(partitions(n,n))
sources = [s for s in parts if bounds(s)[0] <= 17 and bounds(s)[1] <= 26]
basis = [s for s in parts if any(below(s,m) for m in sources)]
N = len(basis)
T = max((a+K*l-n)//2 for a,l in map(bounds,sources))
print("sources (mu,A,L,dominated targets):",
      [(m,*bounds(m),sum(below(s,m) for s in parts)) for m in sources])
print("Gram dimension, maximum recovery degree:", N,T,flush=True)

# For each monomial weight, (2.5) has at most n! 2^n summands.
# The Schur alternant extracts a signed sum of at most n! such weights.
# Thus this bounds the entire l1 norm of each bivariate coefficient.
amp = factorial(n)**2 * 2**n
bits = (2*amp*comb(T+n-1,n-1)).bit_length()+1
Q = 1 << bits
M = 1 << (bits*(T+1))
mask = M-1
fac = factorial(n)
v2 = (fac & -fac).bit_length()-1
ext = M << v2

def beads(p):
    return tuple((p[i] if i<len(p) else 0)+n-1-i for i in range(n))

@cache
def chi(b,rho):
    if not rho:
        return int(b == beads(()))
    r, rest = rho[0],rho[1:]
    total = 0
    for i,x in enumerate(b):
        y = x-r
        if y >= 0 and y not in b:
            h = sum(y<z<x for z in b)
            bb = tuple(sorted(b[:i]+b[i+1:]+(y,),reverse=True))
            total += (-1)**h * chi(bb,rest)
    return total

X = [[chi(beads(s),r) for r in parts] for s in basis]
z = [prod(i**u*factorial(u) for i,u in Counter(r).items()) for r in parts]
mult = [fac//v for v in z]
for i in range(N):
    for j in range(i+1):
        assert sum(a*b*c for a,b,c in zip(X[i],X[j],mult)) == (fac if i==j else 0)

w1 = {r:(1-Q**r)*pow(1-pow(Q,K*r,ext),-1,ext)%ext for r in range(1,n+1)}
weights = []
for r,c in zip(parts,mult):
    for i in r:
        c = c*w1[i]%ext
    weights.append(c)

# Factor the Gram matrix scaled by the odd scalar n! / 2^v2(n!).
G = []
for i in range(N):
    row = []
    wx = [w*a for w,a in zip(weights,X[i])]
    for j in range(i+1):
        x = sum(a*b for a,b in zip(wx,X[j])) % ext
        assert x % (1<<v2) == 0
        row.append(x>>v2)
    G.append(row)

lower = [[0]*i for i in range(N)]
for j in range(N):
    assert G[j][j]&1
    inv = pow(G[j][j],-1,M)
    for i in range(j+1,N):
        f = lower[i][j] = G[i][j]*inv & mask
        for h in range(j+1,i+1):
            G[i][h] = (G[i][h]-f*G[h][j]) & mask
print("shared LDL factorization complete; signed digit bits:",bits,flush=True)

def specialize(layers,k,A,L):
    D = A+k*L-n
    p = [0]*(D+n+1)
    for i,h,c in layers:
        p[i+k*h] += c
    for _ in range(n):
        p = list(accumulate(p))
    assert not any(p[D+1:])
    p = p[:D+1]
    assert p == p[::-1]
    return p

def diffs(v):
    while v:
        yield v[0]
        v = [b-a for a,b in zip(v,v[1:])]

small = {k:Counter() for k in range(1,K)}
layer_signs = Counter()
newton = Counter()
first_bad_diff = {}
first_neg = {}
examples = []
pairs = 0
for mu in sources:
    A,L = bounds(mu)
    D = A+K*L-n
    s = basis.index(mu)
    vec = [0]*(s+1)
    vec[s] = prod((Q**(a+K*l)-1)//(Q-1) for a,l in cells(mu)) & mask
    for i in range(s-1,-1,-1):
        vec[i] = -sum(lower[h][i]*vec[h] for h in range(i+1,s+1)) & mask
    for i,packed in enumerate(vec):
        lam = basis[i]
        if not below(lam,mu):
            assert packed == 0
            continue
        pairs += 1
        half = []
        for d in range(D//2+1):
            digit = packed & (Q-1)
            if digit >= Q//2:
                digit -= Q
            assert abs(digit) <= amp*comb(d+n-1,n-1)
            half.append(digit)
            packed = (packed-digit)//Q
        F = half + half[:(D+1)//2][::-1]
        J = F
        for _ in range(n):
            J = [x-y for x,y in zip(J+[0],[0]+J)]
        layers = [(d%K,d//K,c) for d,c in enumerate(J) if c]
        assert all(i<=A and h<=L for i,h,c in layers)
        assert sum(abs(c) for i,h,c in layers) <= amp
        layer_signs.update(1 if c>0 else -1 for i,h,c in layers)

        grid = {}
        for k in range(1,K+n):
            p = specialize(layers,k,A,L)
            if k == K:
                assert p == F
            if k == 1 and lam != mu:
                assert not any(p)
            if min(p)<0 and "candidate" not in first_neg:
                d = next(d for d,c in enumerate(p) if c<0)
                first_neg["candidate"] = mu,lam,k,d,p[d]
            if k < K:
                st = small[k]
                st["positive"] += sum(c>0 for c in p)
                st["negative"] += sum(c<0 for c in p)
                st["zero"] += p.count(0)
                st["vanished"] += int(not any(p))
                if any(p):
                    lo = next(d for d,c in enumerate(p) if c)
                    st["gapped"] += int(0 in p[lo:len(p)-lo])
                if mu==(5,4,2,1) and lam==(3,3,3,2,1) and k in (2,3,4,17):
                    nz = [d for d,c in enumerate(p) if c]
                    examples.append((k,len(p)-1,(min(nz),max(nz)) if nz else None,
                                     p[len(p)//2]))
            else:
                grid[k] = p

        for j in range(L//2+1):
            for r in range(17):
                values = [grid[k][j*k+r] for k in range(K,K+n)]
                newton["fixed chambers"] += 1
                for a,c in enumerate(diffs(values)):
                    newton["fixed", (c>0)-(c<0)] += 1
                    if c<0:
                        first_bad_diff.setdefault("fixed",(mu,lam,j,r,a,c))
            # u=r-17, v=k-r-1: k=18+u+v. Total degree at most 11.
            table = [list(diffs([grid[K+u+v][j*(K+u+v)+17+u]
                                 for v in range(n-u)])) for u in range(n)]
            newton["two-variable chambers"] += 1
            for b in range(n):
                for a,c in enumerate(diffs([table[u][b] for u in range(n-b)])):
                    newton["two-variable", (c>0)-(c<0)] += 1
                    if c<0:
                        first_bad_diff.setdefault("two-variable",(mu,lam,j,a,b,c))
    print("finished",mu,flush=True)

print("dominated pairs:",pairs,"layer sign counts:",dict(layer_signs))
print("k : positive slots, zero slots, negative slots, vanished polys, gapped nonzero polys")
for k,st in small.items():
    print(k,*(st[t] for t in ("positive","zero","negative","vanished","gapped")))
print("Newton chambers and difference signs:",dict(newton))
print("first negative differences:",first_bad_diff)
print("negative coefficient candidates:",first_neg)
print("mu=(5,4,2,1), lambda=(3,3,3,2,1): k,D,support endpoints,[q^ceil(D/2)]",
      examples)
```
