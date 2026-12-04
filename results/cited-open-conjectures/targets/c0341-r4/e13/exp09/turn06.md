```python
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from scipy.optimize import linprog
import numpy as np

# Two-pole signatures retain cut-label XOR, both parity distances capped
# at 15, and every extendible overlap of the two pole color sets.
B = 96
DIG = (1 << B)-1
LEGAL = 16712859242511584

def enum(R):
    def path(L):
        out = defaultdict(int)
        for x in range(L+1):
            h = L+x
            d = [15,15]
            d[h%2] = min(15,h)
            out[x%2,*d,R.path(h)] += 1 << (B*x)
        return out

    def series(A,C):
        out = defaultdict(int)
        for (p,e,o,m),v in A.items():
            for (q,f,t,n),w in C.items():
                out[p^q,min(15,e+f,o+t),min(15,e+t,o+f),R.series(m,n)] += v*w
        return out

    def diamond(C):
        out = defaultdict(int)
        for p,a,b in product(range(2),repeat=3):
            hs = (1+a,1+(p^a),1+b,1+(p^b))
            h1,h2,h3,h4 = hs
            for (q,e,o,m),v in C.items():
                if q!=(a^b): continue
                ds = (e,o)
                if any(h+ds[1^(h%2)]<15 for h in (h1+h3,h2+h4)): continue
                d = [15,15]
                for h in (h1+h2,h3+h4): d[h%2] = min(d[h%2],h)
                for h in (h1+h4,h2+h3):
                    for i,t in enumerate(ds):
                        j = i^(h%2)
                        d[j] = min(d[j],h+t)
                out[p,*d,R.diamond(hs,m)] += v << (B*(sum(hs)-4))
        return out

    D = diamond(path(11))
    DD = series(D,D)
    cap = diamond(series(path(7),DD))
    link = series(series(DD,path(1)),DD)
    CC = series(cap,cap)
    good = bad = 0
    for (p,e,o,m),v in CC.items():
        for (q,f,t,n),w in link.items():
            if p==q and min(e+t,o+f)>=15:
                if R.meet(m,n): good += v*w
                else: bad += v*w
    unpack = lambda z: [(z >> (i*B)) & DIG for i in range(144)]
    G,U = unpack(good),unpack(bad)
    assert sum(G)+sum(U)==LEGAL and G[22]+U[22]==6458
    print(R.name,"piece signature counts",(len(D),len(DD),len(cap),len(link)),
          "good",sum(G),"bad",sum(U),"bad at 22",U[22],
          "first and last nonzero bad sizes",
          [(i,c) for i,c in enumerate(U) if c][:6],
          [(i,c) for i,c in enumerate(U) if c][-3:],flush=True)
    return G,U

def mask(lo,hi):
    return ((1<<(hi+1))-1)^((1<<lo)-1)

class Integer13:
    name = "exact (13:6) coloring"
    def path(self,h):
        return mask(0,min(6,h//2)) if h%2 else mask(max(0,6-h//2),6)
    def meet(self,m,n): return m&n
    @lru_cache(None)
    def series(self,m,n):
        z = 0
        for i,j in product(range(7),repeat=2):
            if (m>>i)&(n>>j)&1:
                z |= mask(max(0,i+j-6,5-i-j),6-abs(i-j))
        return z

    @lru_cache(None)
    def profiles(self,t,h1,h2):
        N = (t,6-t,6-t,1+t)
        m1,m2 = self.path(h1),self.path(h2)
        return [(i,j,k,6-i-j-k) for i,j,k in product(*(range(1+w) for w in N[:3]))
                if 0<=6-i-j-k<=N[3] and (m1>>(i+j))&(m2>>(i+k))&1]

    @lru_cache(None)
    def central(self,t,hs):
        h1,h2,h3,h4 = hs
        N = (t,6-t,6-t,1+t)
        z = 0
        for a in self.profiles(t,h1,h2):
            for b in self.profiles(t,h3,h4):
                lo = sum(max(0,i+j-c) for i,j,c in zip(a,b,N))
                hi = sum(min(i,j) for i,j in zip(a,b))
                z |= mask(lo,hi)
        return z

    @lru_cache(None)
    def diamond(self,hs,m):
        return sum(1<<t for t in range(7) if self.central(t,hs)&m)

enum(Integer13())

# Continuous pole overlaps, in units where a palette has mass P and each
# vertex receives mass k. Feasible overlaps form a closed rational interval.
# On gluing, a color permutation can match ANY two pole pairs of equal overlap
# after clearing denominators. Interpolate rationally for intermediate values.
J = tuple(range(16))
def incidence(*vs):
    M = sum(1<<v for v in vs)
    return tuple(int(h&M==M) for h in J)
E = [incidence(),*(incidence(v) for v in range(4))]
ARM = [incidence(u,v) for u,v in ((0,2),(2,1),(0,3),(3,1))]
CENTER = incidence(2,3)
POLES = incidence(0,1)
def neg(row): return tuple(-a for a in row)
def dot(a,b): return sum(t*s for t,s in zip(a,b))
def rational(v): return [F(float(t)).limit_denominator(10**7) for t in v]

class Fractional:
    def __init__(self,P,k):
        self.P,self.k,self.d = P,k,P-2*k
        self.name = f"fractional target {P}/{k}"
        self.eq = [P,k,k,k,k]
    def path(self,h):
        k,d = self.k,self.d
        return (0,min(k,(h//2)*d)) if h%2 else (max(0,k-(h//2)*d),k)
    def meet(self,a,b):
        return a is not None and b is not None and max(a[0],b[0])<=min(a[1],b[1])
    @lru_cache(None)
    def series(self,a,b):
        if a is None or b is None: return None
        l,u = a; r,v = b
        return (max(0,l+r-self.k,3*self.k-self.P-u-v),
                self.k-max(0,l-v,r-u))

    def arm_constraints(self,hs):
        U,b = [],[]
        for h,z in zip(hs,ARM):
            if h==1: U.append(z); b.append(0)
            else:
                assert h==2
                U.append(neg(z)); b.append(self.d-self.k)
        return U,b

    def extrema(self,U,b,z):
        vals = []
        for obj in (z,neg(z)):
            res = linprog(obj,A_ub=U,b_ub=np.asarray(b,float),A_eq=E,b_eq=self.eq,
                          bounds=(0,None),method="highs-ds")
            if not res.success: raise RuntimeError(res.message)
            x = rational(res.x)
            assert min(x)>=0 and [dot(r,x) for r in E]==self.eq
            assert all(dot(r,x)<=s for r,s in zip(U,b))
            y,w = rational(res.eqlin.marginals),rational(res.ineqlin.marginals)
            assert max(w)<=0 and all(dot(c,y)+dot(v,w)<=h
                                    for c,v,h in zip(zip(*E),zip(*U),obj))
            val = dot(obj,x)
            assert val==dot(self.eq,y)+dot(b,w)
            vals.append(val)
        return vals[0],-vals[1]

    @lru_cache(None)
    def center_range(self,hs):
        U,b = self.arm_constraints(hs)
        return self.extrema(U,b,CENTER)

    @lru_cache(None)
    def diamond(self,hs,m):
        if not self.meet(m,self.center_range(hs)): return None
        U,b = self.arm_constraints(hs)
        U += [neg(CENTER),CENTER]; b += [-m[0],m[1]]
        return self.extrema(U,b,POLES)

for P,k in ((13,6),(132,61)):
    enum(Fractional(P,k))
```
