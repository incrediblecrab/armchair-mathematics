```python
from itertools import combinations
from functools import lru_cache
from math import prod
import numpy as np

p = 1000000007
seed = "++++++++++----++++++-+-++--++++-+--+++++-+-++-++++-++--++----+--+-----"
seedchi = dict(zip(combinations(range(8), 4), (1 if c == "+" else -1 for c in seed), strict=True))
parent = (0,1,2,3,4,5,6,7,0,1)
inf = 10
E = (1 << 11) - 1
I = 1 << inf
v = 1 << 2
def parity(a):
    return (-1)**sum(x > y for j,x in enumerate(a) for y in a[j+1:])
def base(a):
    a = tuple(parent[j] for j in a)
    return 0 if len(set(a)) < 4 else parity(a)*seedchi[tuple(sorted(a))]
@lru_cache(None)
def lift_sorted(a):
    if a[-1] == inf:
        return base(a[:-1])
    # Negative lexicographic heights, first label dominant; infinity points up.
    for j in range(5):
        s = base(a[:j]+a[j+1:])
        if s:
            return (-1)**(j+1)*s
    return 0
def chi(a):
    return 0 if len(set(a)) < 5 else parity(a)*lift_sorted(tuple(sorted(a)))
def mask(a):
    return sum(1 << j for j in a)

cocs = set()
for a in combinations(range(11),4):
    signs = [chi(a+(j,)) for j in range(11)]
    pos,neg = (mask(j for j,s in enumerate(signs) if s == k) for k in (1,-1))
    if pos|neg:
        cocs.update(((pos,neg),(neg,pos)))
T,U = [],[]
for z in range(I):
    y = z | I
    cover = 0
    unbounded = False
    for pos,neg in cocs:
        if not (pos & ~y or neg & y):
            cover |= pos|neg
            unbounded |= not ((pos|neg) & I)
    if cover == E:
        T.append(z)
        if unbounded:
            U.append(z)
groups = lambda S: [sum(z&3 == j for z in S) for j in (3,2,1,0)]
print("cocircuits, feasible, unbounded, bounded:",len(cocs),len(T),len(U),len(T)-len(U))
print("sign(1,2) ++,-+,+-,-- feasible/unbounded:",list(zip(groups(T),groups(U))))
print("membership bitmaps: bit z indexes the positive-sign mask z; order 1..8,1',2'")
for name,S in (("T",T),("U",U)):
    print(name,hex(sum(1<<z for z in S)))

bases = [mask(a) for a in combinations(range(11),5) if lift_sorted(a)]
rank = [max((s&b).bit_count() for b in bases) for s in range(E+1)]
flats = sorted((s for s in range(E+1) if all(rank[s|1<<j]>rank[s] for j in range(11) if not s>>j&1)),key=lambda s:(rank[s],s))
def beta(a,b):
    if a == b:
        return 0
    mu = {}
    for f in flats:
        if a & ~f or f & ~b:
            continue
        mu[f] = 1 if f == a else -sum(m for h,m in mu.items() if not h & ~f)
    return (-1)**(rank[b]-rank[a]-1)*sum(m*(rank[b]-rank[f]) for f,m in mu.items())
N,Q = [],[]
for f in flats:
    if f in (0,E):
        continue
    w = beta(0,f)*beta(f,E)
    if w:
        (N if f&I else Q).append((E^f if f&I else f,w))
print("flat-derived factors (finite monomial mask, exponent): N",N,"Q",Q)
print("simple:",all(rank[mask(a)]==2 for a in combinations(range(11),2)),"beta:",beta(0,E))

den = (2,3,1,7,11,13,17,19,23,29)
d = [prod(den[j] for j in range(10) if s>>j&1) for s in range(I)]
weights = np.array([pow(h,-1,p) for h in d],dtype=np.int64)
def detmod(a):
    n = len(a)
    out = 1
    for i in range(n):
        if not a[i,i]:
            k = np.flatnonzero(a[i+1:,i])
            if not len(k):
                return 0
            j = i+1+int(k[0])
            a[[i,j]] = a[[j,i]]
            out = -out
        pivot = int(a[i,i])
        out = out*pivot % p
        f = a[i+1:,i]*pow(pivot,-1,p) % p
        a[i+1:,i+1:] = (a[i+1:,i+1:] - f[:,None]*a[i,i+1:]) % p
    return out
def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,w in enumerate(b):
            c[i+j] = (c[i+j]+u*w)%p
    while len(c)>1 and not c[-1]:
        c.pop()
    return c
def ev(a,x):
    val = 0
    for h in reversed(a):
        val = (val*x+h)%p
    return val
def interpolate(xs,ys):
    out,b = [0]*len(xs),[1]
    for x,y in zip(xs,ys):
        h = (y-ev(out,x))*pow(ev(b,x),-1,p)%p
        for j,u in enumerate(b):
            out[j] = (out[j]+h*u)%p
        b = mul(b,[-x,1])
    while len(out)>1 and not out[-1]:
        out.pop()
    return out
def detpoly(S):
    arr = np.array(S,dtype=np.int64)
    sep = arr[:,None]^arr
    W = weights[sep]
    cross = (sep & v)!=0
    side = sum(bool(s&v) for s in S)
    bound = min(side,len(S)-side)
    def sample(k):
        a = W.copy()
        a[cross] = (a[cross]*k)%p
        return detmod(a)
    xs = [k*k for k in range(bound+1)]
    poly = interpolate(xs,[sample(k) for k in range(bound+1)])
    assert ev(poly,(bound+1)**2)==sample(bound+1)
    print("order, negative/positive at 3, degree bound, interpolated degree:",
          len(S),(len(S)-side,side),bound,len(poly)-1,flush=True)
    return poly
def rhs_poly(factors):
    out = [1]
    for s,w in factors:
        c = pow(d[s]**2,-1,p)
        b = [1,-c] if s&v else [1-c]
        for _ in range(w):
            out = mul(out,b)
    return out
PU,PF = detpoly(U),detpoly(T)
n,q = rhs_poly(N),rhs_poly(Q)
left,right = mul(PU,q),mul(PF,n)
m = max(len(left),len(right))
diff = [(a-b)%p for a,b in zip(left+[0]*(m-len(left)),right+[0]*(m-len(right)))]
print("degrees N,Q,PU*Q,PF*N:",len(n)-1,len(q)-1,len(left)-1,len(right)-1)
print("nonzero discrepancy coefficients mod p:",sum(bool(a) for a in diff))
print("at t=2: PU,PF,N,Q:",[ev(a,4) for a in (PU,PF,n,q)])
if any(diff):
    for t in range(m+5):
        x = t*t
        if ev(diff,x) and ev(PF,x) and ev(q,x):
            print("witness t,PU,PF,N,Q,discrepancy:",t,*[ev(a,x) for a in (PU,PF,n,q,diff)])
            break
else:
    print("predicted distinct positive t roots and orders:",[(d[s],w) for s,w in N if s&v])
```
