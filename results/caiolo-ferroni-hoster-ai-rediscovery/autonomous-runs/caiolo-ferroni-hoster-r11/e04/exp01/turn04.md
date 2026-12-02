```python
from math import comb, lcm, exp, log, isfinite
from fractions import Fraction as Q
from functools import cache
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def add(p,q,c=1):
    return tuple(x+c*y for x,y in zip(p,q,strict=True))

def stretch(p,d,w):
    out = [0]*(len(p)+d)
    for i,x in enumerate(p):
        for j in range(i,i+d+1):
            out[j] += w*x
    return out

@cache
def boolean(j):
    if j == 0:
        return (1,)
    p = (0,)*(j+1)
    for i in range(j):
        p = add(p,stretch(boolean(i),j-i,(-1)**(j-i+1)*C(j,i)))
    return p

@cache
def product(d,b):
    v = d-1+b
    p = (0,)*(v+1)
    for i in range(d-1):
        for j in range(b+1):
            gap = v-i-j
            p = add(p,stretch(boolean(i+j),gap,(-1)**(gap+1)*C(d,i)*C(b,j)))
    for j in range(b):
        gap = b-j
        p = add(p,stretch(product(d,j),gap,(-1)**(gap+1)*C(b,j)))
    return p

def contribution(r,p):
    gap = r+1-len(p)
    h = stretch(p,gap-1,(-1)**(gap+1))
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i])
        for j in range(r-2*i):
            h[i+j] -= g[-1]*C(r-1-2*i,j)
    assert not any(h)
    return tuple(g)

@cache
def profiles(r):
    U = [contribution(r,boolean(j)) for j in range(r)]
    V = {}
    for d in range(2,r+1):
        V[d] = []
        for b in range(r-d+1):
            p = add(contribution(r,product(d,b)),U[d-1+b],-d)
            if d+b<r:
                p = add(p,U[d+b],-1)
            V[d].append(p)
    return U,V

def at(V,n):
    return tuple(sum(C(n,b)*v[i] for b,v in enumerate(V)) for i in range(len(V[0])))

@cache
def actual(r,n):
    U,V = profiles(r)
    return [at(U,n)]+[at(V[d],n-d) for d in range(2,r+1)]

def ev(v,j,t):
    a,b = t.numerator,t.denominator
    m = len(v)-1
    return sum((-1)**(i+j)*x*a**i*b**(m-i) for i,x in enumerate(v))

def proposals(v,j):
    # Floating point only proposes rational points. Every accepted sign
    # and every ordering of separators is subsequently checked exactly.
    zz = np.roots(np.array(v[::-1],dtype=float))
    assert all(abs(z.imag)<1e-8*(1+abs(z.real)) and z.real<0 for z in zz), (v,zz)
    roots = sorted(-z.real for z in zz)
    lo,hi = roots[j-1:j+1]
    out = set()
    for i in range(1,32):
        x = exp((log(lo)*(32-i)+log(hi)*i)/32)
        for q in (4,12,32,128,1024,max(20,int(8/x))):
            a = Q(float(x)).limit_denominator(q)
            if lo<a<hi:
                out.add(a)
    return sorted(out,key=lambda a:(a.denominator,a.numerator))

def asympt(r):
    n0 = r+1
    ms = [max(0,2*d-r-1) for d in range(2,r+1)]
    den = lcm(*(C(d,m) for d,m in zip(range(2,r+1),ms)))
    def samples(n):
        weights = [den]+[den//C(d,m)*C(n,m) for d,m in zip(range(2,r+1),ms)]
        return [tuple(w*a for a in v) for w,v in zip(weights,actual(r,n))]
    vals = [samples(n) for n in range(n0,n0+r+1)]
    newton = []
    while vals:
        newton.append(vals[0])
        vals = [[add(v,u,-1) for v,u in zip(B,A)] for A,B in zip(vals,vals[1:])]
    assert all(not any(v) for v in newton.pop())
    m = (r-1)//2
    pts = [proposals(newton[-1][0],j) for j in range(1,m)]
    for N in (r+1,r+3,r+6,2*r,3*r,5*r):
        cols = [[tuple(sum(C(N-n0,i-b)*newton[i][d][h] for i in range(b,r))
                       for h in range(m+1)) for d in range(r)] for b in range(r)]
        ts,mins = [],[]
        for j,ps in enumerate(pts,1):
            for t in ps:
                if ts and ts[-1]>=t:
                    continue
                B = [ev(G[0],j,t)+sum(min(0,ev(v,j,t)) for v in G[1:]) for G in cols]
                if B[0]>0 and min(B)>=0:
                    ts.append(t)
                    mins.append(min(B))
                    break
            else:
                break
        if len(ts)==m-1:
            return N,ts,den,mins
    return None

@cache
def codecap(n,w,D):
    w = min(w,n-w)
    if w<D:
        return 1
    return min(C(n,w),n*codecap(n-1,w-1,D)//w,
               n*codecap(n-1,w,D)//(n-w))

def finite_bound(r,n,G,j,t):
    # Condition on one smallest circuit, then apply both constant-weight
    # Johnson caps and the shared (r+1)-superset packing budget.
    base = ev(G[0],j,t)
    if base<=0:
        return base
    delta = {d:ev(G[d-1],j,t) for d in range(2,r+1)}
    charge = {d:C(n-d,r+1-d) for d in delta}
    U = {d:codecap(n,d,r+2-d) for d in delta}
    order = sorted((d for d in delta if delta[d]<0),key=lambda d:Q(delta[d],charge[d]))
    bound = base
    for s in delta:
        value = base+delta[s]
        room = C(n,r+1)-charge[s]
        for d in order:
            if d<max(s,r+2-s):
                continue
            u = U[d]-(d==s)
            if u*charge[d] <= room:
                room -= u*charge[d]
                value += u*delta[d]
            else:
                value += Q(room*delta[d],charge[d])
                break
        bound = min(bound,value)
    return bound

# Endpoints never require a packing inequality. Order a basis before all
# nonbasis elements. Its permutation flags have exactly their Boolean
# descent words, since closure adds no other basis element. Thus every
# gamma coefficient dominates the Boolean one by Theorem 4.9, including
# gamma_0 and gamma_m>0. Only the m-1 interior separators need testing.
G = actual(7,10)
assert add(add(add(G[0],G[4]),G[5]),G[6]) == (69,5618,27906,8678)
for r in range(5,20):
    tail = asympt(r)
    if tail is None:
        print("r",r,"unresolved tail",flush=True)
        continue
    N,ts,den,mins = tail
    misses,changes = [],[]
    low = [None]*len(ts)
    for n in range(r+1,N):
        G = actual(r,n)
        last = Q(0)
        for j,t0 in enumerate(ts,1):
            b = finite_bound(r,n,G,j,t0)
            if t0>last and b>0:
                t = t0
            else:
                for t in proposals(G[0],j):
                    if t<=last or (j<len(ts) and t>=ts[j]):
                        continue
                    b = finite_bound(r,n,G,j,t)
                    if b>0:
                        changes.append((n,j,str(t)))
                        break
                else:
                    misses.append((n,j))
                    continue
            last = t
            h = b.numerator//b.denominator
            low[j-1] = h if low[j-1] is None else min(low[j-1],h)
    print("r",r,"tail N",N,"separators",list(map(str,ts)),
          "Newton scale/minima",den,mins,"finite floors",low,
          "changed finite separators",changes,"uncertified (n,j)",misses,flush=True)
```
