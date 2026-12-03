```python
from functools import lru_cache, reduce
from itertools import accumulate, combinations
from math import comb
import sympy as sp

q, t = sp.symbols("q t")

@lru_cache(None)
def qints(lengths):
    if not lengths:
        return (1,)
    z, k = qints(lengths[:-1]), lengths[-1]
    ans, w = [], 0
    for i in range(len(z)+k-1):
        w += (z[i] if i < len(z) else 0) - (z[i-k] if i >= k else 0)
        ans.append(w)
    return tuple(ans)

def numerator(n):
    h = n-3
    R = n+comb(h,2)+1
    mandatory = {(2,3),(3,4)} | set(combinations(range(4,n+1),2))
    optional = [(1,2,1,0),(2,4,2,1),(3,5,1,0)]
    raw = [[0]*(R+2) for _ in range(5)]
    for mask in range(8):
        edges = mandatory | {(a,b) for i,(a,b,_,_) in enumerate(optional) if mask>>i & 1}
        pred = [0]*(n+1)
        for a,b in edges:
            pred[b] |= 1<<(a-1)
        full = (1<<n)-1

        def column(S):
            return qints(tuple(sorted(1+(S & pred[b]).bit_count()
                         for b in range(1,n+1) if S>>(b-1)&1 and S & pred[b])))

        g = [0]*(len(edges)+1)
        for k,sign in [(2,1),(1,-1)]:
            for small in combinations(range(1,n+1),k):
                S = sum(1<<(v-1) for v in small)
                L = full ^ S
                cross = sum((L & pred[v]).bit_count() for v in small)
                for i,x in enumerate(column(S)):
                    for j,y in enumerate(column(L)):
                        g[cross+i+j] += sign*x*y

        terms = [(0,0,1)]
        for i,(_,_,l,a) in enumerate(optional):
            included = (mask>>i)&1
            s = -1 if included else 1
            terms = [(Q+e,T+f,c*w) for Q,T,c in terms
                     for e,f,w in [(0,0,s),(l,a+1-included,-s)]]
        for Q,T,c in terms:
            for j,v in enumerate(g):
                raw[Q][T+j] += c*v

    F = [[0]*(R+1) for _ in range(5)]
    for Q,z in enumerate(raw):
        assert z[0] == 0
        for j,v in enumerate(z[1:]):
            if v:
                for i in range(h+1):
                    F[Q][j+i] += (-1)**i * comb(h,i)*v
    return F

def specialize(F,n,d):
    R = len(F[0])-1
    z = [0]*(4+d*R+1)
    for Q,row in enumerate(F):
        for j,v in enumerate(row):
            z[4-Q+d*j] += v
    for _ in range(n):
        z = list(accumulate(z))
    assert z[-n:] == [0]*n
    z = z[:-n]
    assert z == z[::-1]
    return z

for n in range(6,19):
    F = numerator(n)
    R = len(F[0])-1
    P = [sp.Poly.from_dict({(j,):v for j,v in enumerate(row) if v},t,domain=sp.ZZ)
         for row in F]
    expected = sp.Poly(2,t,domain=sp.ZZ)
    for h in list(range(1,n-2))+[1,2,1]:
        expected *= sp.Poly(1-t**h,t,domain=sp.ZZ)
    assert sum(P,sp.Poly(0,t,domain=sp.ZZ)) == expected
    common = reduce(lambda a,b: a.gcd(b), P)
    core = [p.exquo(common) for p in P]
    W = sum(abs(v) for row in F for v in row)
    tail = max(n+3, W*(n-1)*(n+3)*R**(n-2)//2+1)
    ds = list(range(1,2*R+4)) + [3*R+7,5*R+1]
    zero, negative = [], []
    for d in ds:
        z = specialize(F,n,d)
        if not any(z):
            zero.append(d)
        if min(z)<0:
            m = next(i for i,v in enumerate(z) if v<0)
            negative.append((d,m,z[m]))
    print("N,R,W,first_tail_d =",n,R,W,tail,
          "tests,max_d,zeros,negatives =",len(ds),max(ds),zero,negative,flush=True)
    if n in (6,7,8,12,16):
        print("common(t) =",sp.factor(common.as_expr()),
              "\nremaining(q,t) =",sp.factor(sum(q**i*p.as_expr() for i,p in enumerate(core))),
              flush=True)
    if n==6:
        print("N=6,d=1 shifted coefficient vector =",specialize(F,n,1),flush=True)
```
