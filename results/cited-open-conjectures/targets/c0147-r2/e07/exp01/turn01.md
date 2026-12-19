```python
from math import comb, factorial, prod
from functools import cache
from itertools import accumulate
from collections import Counter

mu = (5, 3, 2, 1)
n = sum(mu)
cells = [(v-j, 1+sum(w >= j for w in mu[a+1:]))
         for a, v in enumerate(mu) for j in range(1, v+1)]
A, L = map(sum, zip(*cells))
def D(k): return A+k*L-n

def partitions(n, top):
    if not n:
        yield ()
    for a in range(min(n, top), 0, -1):
        for p in partitions(n-a, a):
            yield (a,)+p

rho = list(partitions(n, n))
targets = [p for p in rho if all(sum(p[:i]) <= sum(mu[:i]) for i in range(1,n+1))]
assert targets[0] == mu and (A,L) == (14,21)

@cache
def chi(beta, cycles):
    if not cycles:
        return 1
    r = cycles[0]
    ans = 0
    for v in beta:
        w = v-r
        if w >= 0 and w not in beta:
            nxt = tuple(sorted((set(beta)-{v}) | {w}, reverse=True))
            ans += (-1)**sum(w < u < v for u in beta) * chi(nxt, cycles[1:])
    return ans

N = factorial(n)
z = [prod(r**m * factorial(m) for r,m in Counter(p).items()) for p in rho]
C = [[chi(tuple((p[i] if i<len(p) else 0)+n-1-i for i in range(n)), t)
      for t in rho] for p in targets]
Ct = list(zip(*C))
M = [[v*(N//zz) for v,zz in zip(row,z)] for row in C]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
assert all(dot(row, col) == N*(i==j)
           for i,row in enumerate(M) for j,col in enumerate(C))

def ratio(v, a, b):
    # Multiply the truncated series by (1-q^a)/(1-q^b).
    for i in range(len(v)-1, a-1, -1):
        v[i] -= v[i-a]
    for i in range(b, len(v)):
        v[i] += v[i-b]

def gram(k, end):
    g = [1]+[0]*end
    for a,l in cells:
        ratio(g, a+k*l, 1)
    weights = []
    for t in rho:
        w = [1]+[0]*end
        for r in t:
            ratio(w,r,k*r)
        weights.append([(i,v) for i,v in enumerate(w) if i and v])
    F = [[] for _ in targets]
    Y = [[] for _ in rho]
    for d in range(end+1):
        tail = [sum(v*y[d-i] for i,v in wt if i<=d) for wt,y in zip(weights,Y)]
        f = [g[d]]
        for row in M[1:]:
            a,b = divmod(-dot(row,tail),N)
            assert not b
            f.append(a)
        for col,y in zip(Ct,Y):
            y.append(dot(col,f))
        for row,v in zip(F,f):
            row.append(v)
    return F,Y

k0 = A+1
F,Y = gram(k0,D(k0))
assert all(row == row[::-1] for row in F)
# U = product_{j=1}^n (1-q^(kj)) clears every Gram denominator.
# This bound is the degree of U times a Gram residual.
end = D(k0)+k0*n*(n+1)//2-(k0-1)*n
WY = []
for y,t in zip(Y,rho):
    w = y+[0]*(end+1-len(y))
    for r in t:
        ratio(w,r,k0*r)
    WY.append(w)
for col in zip(*WY):
    assert all(dot(row,col)==0 for row in M[1:])

layers = []
for row in F:
    v = row+[0]*n
    for _ in range(n):
        for i in range(len(v)-1,0,-1):
            v[i] -= v[i-1]
    assert v == [-x for x in reversed(v)]
    layers.append([(d%k0,d//k0,b) for d,b in enumerate(v) if b])
print("source, targets, exact zero Gram residuals, degree checked:",
      mu,len(targets),len(targets)-1,end)
print("decoded positive and negative entries:",
      sum(b>0 for B in layers for _,_,b in B),sum(b<0 for B in layers for _,_,b in B))

def specialize(u,k,end):
    # Eleven prefix sums convolve each b_ih with binom(d-i-kh+10,10).
    v = [0]*(end+1)
    for i,h,b in layers[u]:
        if i+k*h <= end:
            v[i+k*h] += b
    for _ in range(n):
        v = list(accumulate(v))
    return v

def negative(u,k,d,v):
    check = gram(k,d)[0][u][d]
    assert check == v < 0
    print("GRAM-VERIFIED COUNTEREXAMPLE:",mu,targets[u],k,d,v,flush=True)
    raise SystemExit

example = targets.index((3,3,2,2,1))
counts = Counter()
for k in range(1,k0):
    stats = Counter()
    for u,B in enumerate(layers):
        m = D(k)//2
        choose = [comb(d+10,10) for d in range(m+1)]
        half = [sum(b*choose[d-i-k*h] for i,h,b in B if i+k*h<=d) for d in range(m+1)]
        assert half == specialize(u,k,m)
        for d,v in enumerate(half):
            if v<0:
                negative(u,k,d,v)
        full = half + (half[-2::-1] if D(k)%2==0 else half[::-1])
        nz = [d for d,v in enumerate(full) if v]
        stats["positive"] += len(nz)
        stats["zero"] += len(full)-len(nz)
        stats["zero polynomials"] += not nz
        if nz:
            stats["internal zeros"] += nz[-1]-nz[0]+1-len(nz)
        if k==1:
            assert bool(nz) == (u==0)
        if u==example and k in (2,3,14):
            print("example lambda,k,support endpoints,endpoint value,central degree/value:",
                  targets[u],k,(nz[0],nz[-1]) if nz else (),full[nz[0]] if nz else 0,m,half[m])
    if k>=2:
        print("small k, positive slots, zero slots, identically zero targets, internal zeros:",
              k,stats["positive"],stats["zero"],stats["zero polynomials"],stats["internal zeros"])
        counts.update(stats)
print("small-slope totals k=2..14:",dict(counts))

T = 10
samples = {k:[specialize(u,k,11*k-1) for u in range(len(targets))] for k in range(15,27)}
assert all(samples[15][u] == F[u][:165] for u in range(len(targets)))
def dif(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

# Fallback: use homogeneous layers in x=r-15, y=k-r-1.
# At S=x+y write the polynomial in Bernstein form on v=x/S.
# Each control is a polynomial in S, up to a common positive scale.
fac = [factorial(i) for i in range(T+1)]
fall = [[1]]
for a in range(T):
    p = fall[-1]
    fall.append([v-a*w for v,w in zip([0]+p,p+[0])])

def controls(W):
    m = max((a+b for (a,b),c in W.items() if c),default=0)
    H = [[0]*(l+1) for l in range(m+1)]
    for (a,b),w in W.items():
        if not w: continue
        w *= fac[m]//(fac[a]*fac[b])
        for i,s in enumerate(fall[a]):
            for j,t in enumerate(fall[b]):
                H[i+j][i] += w*s*t
    return [[(fac[m]//comb(m,p))*sum(c*comb(m-l,p-i) for i,c in enumerate(H[l])
                                      if 0<=p-i<=m-l) for l in range(m+1)] for p in range(m+1)]

def cutoff(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p or min(p)>=0: return 0
    if p[-1]<0: return None
    def ok(s):
        return all(sum(p[l]*comb(l,i)*s**(l-i) for l in range(i,len(p)))>=0
                   for i in range(len(p)))
    hi = 1
    while not ok(hi):
        hi *= 2
    lo = 0
    while hi-lo>1:
        mid = (lo+hi)//2
        if ok(mid): hi=mid
        else: lo=mid
    return hi

def chamber_bound(rows,depth=0):
    cuts = [cutoff(p) for p in rows]
    if None not in cuts:
        return max(cuts)
    if depth==8 or cuts[0] is None or cuts[-1] is None:
        return None
    m = len(rows)-1
    left,right = [],[]
    for l in range(m+1):
        left.append([a*2**(m-l) for a in rows[0]])
        right.append([a*2**(m-l) for a in rows[-1]])
        rows = [[x+y for x,y in zip(a,b)] for a,b in zip(rows,rows[1:])]
    c = chamber_bound(left,depth+1)
    d = chamber_bound(right[::-1],depth+1)
    return None if c is None or d is None else max(c,d)

stats = Counter()
pending = {}
unresolved = []
max_band_cut = 0
for u in range(len(targets)):
    for j in range(11):
        for r in range(15):
            w = dif([samples[k][u][j*k+r] for k in range(15,26)])
            if min(w)>=0:
                stats["bands direct"] += 1
                continue
            stats["bands fallback"] += 1
            def evalw(x):
                return sum(v*comb(x,a) for a,v in enumerate(w) if a<=x)
            x = 1
            while min(dif([evalw(x+i) for i in range(T+1)]))<0:
                if evalw(x)<0: negative(u,x+15,j*(x+15)+r,evalw(x))
                x *= 2
            max_band_cut = max(max_band_cut,x)
            for s in range(x):
                v = evalw(s)
                if v<0: negative(u,s+15,j*(s+15)+r,v)
                stats["finite band slots"] += 1
        Ydiff = [dif([samples[16+x+y][u][j*(16+x+y)+15+x] for y in range(T-x+1)])
                 for x in range(T+1)]
        W = {}
        for b in range(T+1):
            for a,w in enumerate(dif([Ydiff[x][b] for x in range(T-b+1)])):
                W[a,b] = w
        if min(W.values())>=0:
            stats["gaps direct"] += 1
        else:
            stats["gaps fallback"] += 1
            bound = chamber_bound(controls(W))
            if bound is None or bound>1200:
                unresolved.append((targets[u],j,bound))
            else:
                pending[u,j] = bound

print("max band fallback shift in k-15:",max_band_cut)
print("max gap fallback cutoff in k-16:",max(pending.values(),default=0))
for u in range(len(targets)):
    bounds = [(j,s) for (a,j),s in pending.items() if a==u]
    for S in range(max((s for j,s in bounds),default=0)):
        k = S+16
        js = [j for j,s in bounds if S<s]
        v = specialize(u,k,(max(js)+1)*k-1)
        for j in js:
            for d in range(j*k+15,(j+1)*k):
                if v[d]<0: negative(u,k,d,v[d])
                stats["finite gap slots"] += 1
print("all-k certificate counts:",dict(stats))
print("unresolved (lambda,j,cutoff):",unresolved)
```
