```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, accumulate
from math import prod, factorial
from time import monotonic

@lru_cache(None)
def weyl(v):
    delta = tuple(range(v-1, -1, -1))
    return [(p, (-1)**sum(p[i] < p[j] for i in range(v) for j in range(i+1,v)))
            for p in permutations(delta)]

def cells(s, k):
    return [w-j+k*(1+sum(u >= j for u in s[i+1:]))
            for i,w in enumerate(s) for j in range(1,w+1)]

def principal_bound(s, v, k):
    # At q=1 the normalized principal specialization in v variables.
    # Monomial positivity bounds every monomial coefficient by this value.
    return prod(j+k*(v-i) for i,w in enumerate(s) for j in range(w))

class Projection:
    def __init__(self, source, targets):
        self.v = v = len(targets[0])
        self.s = s = source+(0,)*(v-len(source))
        self.targets = targets
        ceiling = tuple(accumulate(s))
        delta = tuple(range(v-1,-1,-1))
        self.rows = {}

        def visit(a):
            if a in self.rows or a == s:
                return
            edges = {}
            for p,sg in weyl(v)[1:]:
                b = tuple(a[i]+delta[i]-p[i] for i in range(v))
                if min(b)<0:
                    continue
                h = tuple(sorted(b,reverse=True))
                if any(x>y for x,y in zip(accumulate(h),ceiling)):
                    continue
                assert h>a
                if h not in edges:
                    edges[h] = [0,Counter()]
                edges[h][0] += sg
                for ep in zip(b,p):
                    edges[h][1][ep] += sg
            self.rows[a] = [(h,z,[(i,j,c) for (i,j),c in w.items() if c])
                            for h,(z,w) in edges.items()]
            for h in edges:
                visit(h)
        for t in targets:
            visit(t)
        self.order = sorted(self.rows,reverse=True)

    def evaluate(self,k,B):
        # V D_1 P = E_source V P, with V=det(x_i^(v-j)).
        # A permutation p of the Vandermonde exponents contributes
        # sign(p)*sum_i q^(b_i+k*p_i) on the monomial x^b.
        v,s = self.v,self.s
        Q = 1<<B
        br = lambda j: ((1<<(B*j))-1)//(Q-1)
        M = {s:prod(br(j) for j in cells(s,k))}
        eig = lambda a: sum(1<<(B*(x+k*(v-i-1))) for i,x in enumerate(a))
        E = eig(s)
        schur = {}
        for a in self.order:
            zsum = 0
            buckets = defaultdict(int)
            for h,z,weights in self.rows[a]:
                val = M[h]
                if z:
                    zsum += z*val
                for i,j,c in weights:
                    buckets[i+k*j] += c*val
            num = sum(x<<(B*e) for e,x in buckets.items()) - E*zsum
            den = E-eig(a)
            lo = (den & -den).bit_length()-1
            assert not (num & ((1<<lo)-1))
            M[a],rem = divmod(num>>lo,den>>lo)
            assert rem == 0 and M[a]>=0
            if a in self.targets:
                schur[a] = M[a]+zsum
        return [schur[t] if t!=s else M[s] for t in self.targets]

def decode(x,B,D):
    Q = 1<<B
    coeff = []
    for _ in range(D+1):
        x,r = divmod(x,Q)
        if 2*r>Q:
            x += 1
            r -= Q
        coeff.append(r)
    assert x==0 and coeff==coeff[::-1]
    return coeff

def times_br(a,j):
    b = []
    z = 0
    for i in range(len(a)+j-1):
        if i<len(a):
            z += a[i]
        if i>=j:
            z -= a[i-j]
        b.append(z)
    return b

def family(kind,h):
    if kind=='m':
        m=h
        return ((2*m,m+1,m-1,1), (2*m-1,m+1,m-1),
                [(2*m-2,m+1,m,2)], [(2*m-2,m,m-1,2)],
                lambda k:([],[k,2*m-1+4*k]))
    r=h
    targets=[(r,)*5,(r+1,r+1,r,r-1,r-1)]
    return ((2*r,r+3,r-1,r-2),(2*r,r+2,r+1,r-3),
            targets,targets,lambda k:([r-1+3*k,r+3*k],[r+2+4*k,r-3+2*k]))

def scan(kind,h,ks=range(2,9)):
    tic=monotonic()
    s,u,ts,us,ratio=family(kind,h)
    P=Projection(s,ts)
    totals=[[0,0,0,0] for _ in ts]  # checked half, positive, negative, descents
    leading=[[] for _ in ts]
    for k in ks:
        v=P.v
        height=factorial(v)*max(principal_bound(a,v,k) for a in (s,u))
        B=8*((((2*height).bit_length())+7)//8)
        Q=1<<B
        br=lambda j: ((1<<(B*j))-1)//(Q-1)
        top,bot=ratio(k)
        assert Counter(cells(s,k)+top)==Counter(cells(u,k)+bot)
        D0=sum(j-1 for j in cells(s,k))
        D=sum(j-1 for j in cells(u,k))
        values=P.evaluate(k,B)
        if h==(3 if kind=='m' else 4) and k==2:
            independent=Projection(u,us).evaluate(k,B)
        else:
            independent=None
        for t,(x,T) in enumerate(zip(values,ts)):
            quot,rem=divmod(x*prod(br(j) for j in top),prod(br(j) for j in bot))
            assert rem==0
            if independent is not None:
                assert quot==independent[t]
            a,b=decode(x,B,D0),decode(quot,B,D)
            lhs,rhs=a,b
            for j in top:
                lhs=times_br(lhs,j)
            for j in bot:
                rhs=times_br(rhs,j)
            assert lhs==rhs
            half=b[:D//2+1]
            data=[len(half),sum(z>0 for z in half),sum(z<0 for z in half),
                  sum(y<x for x,y in zip(half,half[1:]))]
            totals[t]=[l+n for l,n in zip(totals[t],data)]
            e=next((i for i,z in enumerate(b) if z),None)
            leading[t].append((e,b[e]) if e is not None else None)
            if data[2]:
                d=next(i for i,z in enumerate(half) if z<0)
                print("HIT",u,us[t],k,d,b[d],flush=True)
            if independent is not None:
                print("direct check",u,us[t],"k",k,"D",D,
                      "first terms",b[e:e+5] if e is not None else [],
                      "mid",half[-1],"N(1)",sum(b),flush=True)
    print(kind,h,"states",len(P.order),"half stats",totals,"leading",leading,
          "seconds",round(monotonic()-tic,2),flush=True)

for m in range(3,10):
    scan('m',m)
for r in (4,5):
    scan('r',r)
```
