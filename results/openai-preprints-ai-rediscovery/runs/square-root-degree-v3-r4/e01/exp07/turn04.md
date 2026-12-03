```python
from functools import lru_cache
from itertools import permutations
from fractions import Fraction as F
from math import prod

# Test whether the cubic charge obstruction amplifies under block composition.
# A block state is its restricted Boolean table up to permutations of the
# remaining inputs, NOT input sign flips (which do not preserve charge).
def cut(n,t,j):
    xs = [x for x in range(1<<n) if not (x>>j)&1]
    return tuple(sum(((t>>(x|(b<<j)))&1)<<i for i,x in enumerate(xs))
                 for b in (0,1))

@lru_cache(None)
def actions(n):
    return [tuple(sum(((x>>p[i])&1)<<i for i in range(n)) for x in range(1<<n))
            for p in permutations(range(n))]

@lru_cache(None)
def canon(n,t):
    for j in range(n):
        a,b = cut(n,t,j)
        if a==b:
            return canon(n-1,a)
    return n,min(sum(((t>>x)&1)<<i for i,x in enumerate(p)) for p in actions(n))

def block(n,t):
    B=1<<n
    data=[]
    @lru_cache(None)
    def visit(k,u):
        opts=[]
        for j in range(k):
            a,b=cut(k,u,j)
            c=(a.bit_count()-b.bit_count())*(2*B>>k)
            opts.append((c,visit(*canon(k-1,a)),visit(*canon(k-1,b))))
        i=len(data)
        data.append(((2*u.bit_count()-(1<<k))*(B>>k),
                     sum(c for c,_,_ in opts),tuple(sorted(set(opts)))))
        return i
    root=visit(*canon(n,t))
    assert root==len(data)-1
    return data

def walsh(n,t):
    return [sum((2*((t>>x)&1)-1)*(-1)**((x&s).bit_count()) for x in range(1<<n))
            for s in range(1<<n)]

def compose(m,g,n,h):
    data=block(n,h)
    B=1<<n
    W=walsh(m,g)
    d=max(s.bit_count() for s,c in enumerate(W) if c)
    terms=[[(c*B**(d-s.bit_count()),tuple(k for k in range(m) if k!=j and s>>k&1))
            for s,c in enumerate(W) if c and s>>j&1] for j in range(m)]
    @lru_cache(None)
    def deriv(means):
        return tuple(sum(c*prod(means[k] for k in ks) for c,ks in row) for row in terms)
    scale=1<<(m*n)
    @lru_cache(None)
    def dp(state):
        ds=deriv(tuple(data[i][0] for i in state))
        if sum(q*data[i][1] for q,i in zip(ds,state))<=0:
            return 0
        best=m*n*scale
        for j,i in enumerate(state):
            left,right=state[:j],state[j+1:]
            for c,a,b in data[i][2]:
                subtotal=dp(left+(a,)+right)+dp(left+(b,)+right)
                assert subtotal%2==0
                best=min(best,(ds[j]*c>0)*scale+subtotal//2)
        return best
    v=F(dp((len(data)-1,)*m),scale)
    degh=max(s.bit_count() for s,c in enumerate(walsh(n,h)) if c)
    print("outer",hex(g),"inner",hex(h),"arity",m*n,"degree",d*degh,
          "R",v,"R/deg",v/(d*degh),"DP states",dp.cache_info().currsize)

maj=sum(1<<x for x in range(8) if x.bit_count()<2)
f5=0x111b2777
f6=0x8007135715371ffe
for n,t in [(3,maj),(5,f5),(6,f6)]:
    data=block(n,t)
    print("block",hex(t),"types",len(data),"root query options",len(data[-1][2]),
          "scaled means",sorted(set(z[0] for z in data)))
for m,g,n,h in [(1,1,6,f6),(3,maj,3,maj),(3,maj,5,f5),(3,maj,6,f6),
                (5,f5,3,maj),(6,f6,3,maj)]:
    compose(m,g,n,h)
```
