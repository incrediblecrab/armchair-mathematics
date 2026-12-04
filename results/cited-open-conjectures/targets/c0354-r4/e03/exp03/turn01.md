```python
from math import comb
from bisect import bisect_left
from itertools import accumulate
from functools import cache, lru_cache
from time import monotonic

@cache
def K(m,t):
    if t <= 0:
        return 1 << m
    if t > m:
        return 0
    r = m - ((m-t) % 2)
    return (1 << (m-r)) * sum(comb(r,i) for i in range((r-t)//2+1))

@lru_cache(maxsize=65536)
def shadow(m,r,x,j):
    # Upper j-shadow of the first x lexicographic r-sets.
    if not x:
        return 0
    if j == 0:
        return x
    if x == comb(m,r):
        return comb(m,r+j)
    h = comb(m-1,r-1)
    if x <= h:
        return shadow(m-1,r-1,x,j)
    return comb(m-1,r+j-1) + shadow(m-1,r,x-h,j)

class Side:
    def __init__(self,m,t):
        self.m,self.t = m,t
        N = 1 << m
        levels = tuple(accumulate(comb(m,i) for i in range(m+1)))
        @lru_cache(maxsize=32768)
        def cap(x,c):
            # Largest compatible opposite section when c trace bits coincide.
            d = t-c-1
            if not x or d < 0:
                return N
            r = bisect_left(levels,x)
            if r+d > m:
                return 0
            before = levels[r-1] if r else 0
            full = levels[r+d-1] if r+d else 0
            return N - full - shadow(m,r,x-before,d)
        self.cap = cap
        self.base = K(m,t)
        self.top = K(m,t-2)
        self.total = K(m+2,t)
        self.slice = K(m+1,t)
        self.other_slice = K(m+1,t-1)

    def verify(self,z):
        return (0 <= z[0] <= z[1] <= z[2] <= z[3] <= (1 << self.m)
                and all(z[j] <= self.cap(z[i],(i&j).bit_count())
                        for i in range(4) for j in range(4)))

    def table(self,f,l):
        return (min(l,self.cap(f,0)),min(l,self.cap(l,0)),l,f)

    def box(self,B):
        # f = full trace, l = larger singleton. At fixed f,l the two
        # remaining sections can simultaneously take their largest sizes.
        a,b,c,d = B
        a = max(a,c)
        b = min(b,self.cap(c,1))
        if a>b:
            return None
        d = min(d,b,self.cap(a,1))
        # Below the self-compatible baseline, increasing l up to its
        # allowed maximum (or the baseline) loses no section members.
        c = max(c,min(self.base,a,self.cap(b,1)))
        if c>d:
            return None
        e = min(d,self.cap(a,0),self.base)
        s = min(d,self.cap(c,0),self.base)
        hi = (min(e,s),s,d,b)
        el = min(hi[0]+d,self.slice)
        els = min(el+s,self.total-a)
        tot = min(els+b,el+min(s+b,self.other_slice),self.total)
        return (a,b,c,d),hi,(hi[0],el,els,tot)

def weighted(U,V):
    # Weights on coordinates (empty,large,small,full), descending.
    e,s,l,f = V[1]
    E,EL,ELS,T = U[2]
    return (f-l)*E + (l-s)*EL + (s-e)*ELS + e*T

def dot(u,v):
    # Arrange the larger singleton of each table opposite the other's.
    return u[0]*v[3]+u[1]*v[1]+u[2]*v[2]+u[3]*v[0]

def check_small():
    for m in range(3,6):
        order = sorted(range(1<<m),key=lambda x: (x.bit_count(),
                       tuple(i for i in range(m) if x>>i&1)))
        for t in (2,3):
            D = Side(m,t)
            for x in range((1<<m)+1):
                for c in range(3):
                    d = t-c-1
                    h = sum(any((y^z).bit_count()<=d for z in order[:x])
                            for y in order)
                    assert (1<<m)-D.cap(x,c)==h
check_small()

def run(k,deadline):
    t = 2*k
    a,b,n = 4*k-1,4*k,8*k+1
    A,B = Side(a,t),Side(b,t)
    M = max(K(i,t)*K(n-i,t) for i in range(t,n-t+1))
    assert M == 2*K(b,t)**2
    P = sum(comb(a,i) for i in range(k))
    Q = P+comb(a,k)
    u,v = (P,P,Q,Q),(B.base,)*4
    assert A.verify(u) and B.verify(v) and dot(u,v)==M
    root = lambda D: D.box((D.base,D.top,0,min(D.top,K(D.m,t-1))))
    stack = [(root(A),root(B))]
    nodes = 0
    while stack:
        U,V = stack.pop()
        nodes += 1
        if nodes % 2048 == 0 and monotonic() >= deadline:
            print("OPEN",k,"M",M,"boxes visited",nodes,"pending",len(stack)+1,flush=True)
            return
        if min(weighted(U,V),weighted(V,U),U[2][3]*V[2][3]//4) <= M:
            continue
        bounds = U[0]+V[0]
        widths = [(bounds[j+1]-bounds[j])*(B.base if j<4 else A.base)
                  for j in (0,2,4,6)]
        h = max(range(4),key=widths.__getitem__)
        if not widths[h]:
            u = A.table(bounds[0],bounds[2])
            v = B.table(bounds[4],bounds[6])
            assert A.verify(u) and B.verify(v)
            if dot(u,v)>M:
                print("COUNTEREXAMPLE",k,"u masks 0,1,2,3",u,
                      "v masks 0,1,2,3",(v[0],v[2],v[1],v[3]),
                      "score",dot(u,v),"M",M,flush=True)
                return True
            continue
        D,Z = (A,U) if h<2 else (B,V)
        j = 2*(h%2)
        z = Z[0]
        mid = (z[j]+z[j+1])//2
        for left,right in ((mid+1,z[j+1]),(z[j],mid)):
            child = D.box(z[:j]+(left,right)+z[j+2:])
            if child is not None:
                stack.append((child,V) if h<2 else (U,child))
    print("EXACT",k,"n",n,"maximum",M,"boxes visited",nodes,
          "tie tables",u if nodes==0 else (P,P,Q,Q),(B.base,)*4,flush=True)

end = monotonic()+235
for k in (1,2,3,4,5,6,8,10,12,16,24):
    if monotonic()+2 >= end:
        break
    if run(k,min(end,monotonic()+27)):
        break
```
