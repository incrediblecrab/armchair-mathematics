```python
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt
from pathlib import Path
from tempfile import mkdtemp
import pickle
from sympy import divisors, factorint

out = Path(mkdtemp(prefix="triple70-"))
D = [d for d in range(1,31) if all(d%(k*k) for k in range(2,isqrt(d)+1))]
def sq(n):
    return n >= 0 and isqrt(n)**2 == n

def insert(b, x):
    while x:
        k = x.bit_length()-1
        if k not in b:
            b[k] = x
            return True
        x ^= b[k]
    return False

def add(P,Q,A,B):
    if P is None or Q is None:
        return Q if P is None else P
    x,y = P
    u,v = Q
    if x == u and y == -v:
        return None
    s = F(v-y,u-x) if x != u else F(3*x*x+2*(A+B)*x+A*B,2*y)
    z = s*s-A-B-x-u
    return (z,s*(x-z)-y)

def torsion(A,B):
    T = [None,(0,0),(-A,0),(-B,0)]
    P = None
    if sq(A) and sq(B):
        x = isqrt(A*B)
        y = isqrt(x*(x+A)*(x+B))
        P = (x,y)
        if all(map(sq,(x,x+A,x+B))):
            r,s,t = -isqrt(x),isqrt(x+A),isqrt(x+B)
            h = r*s+r*t+s*t
            H = (x+h,-y-(r+s+t)*h)
            assert add(H,H,A,B) == P
            P = H
    else:
        # An order-three point is on the identity component. Its abscissa
        # has square denominator, which also divides the leading coefficient 3.
        ab = A*B
        for x in divisors(ab*ab):
            if ((3*x+4*(A+B))*x+6*ab)*x*x == ab*ab and sq(x*(x+A)*(x+B)):
                P = (x,isqrt(x*(x+A)*(x+B)))
                assert add(add(P,P,A,B),P,A,B) is None
                break
    if P is not None:
        old = T[:]
        Q = P
        while Q not in T:
            T.extend(add(Q,R,A,B) for R in old)
            Q = add(P,Q,A,B)
    # Mazur: with full rational 2-torsion the only possible orders are 4,8,12,16.
    return T

def vals(u,v2,A,B):
    w = [u,u+A*v2,u+B*v2]
    for j in range(3):
        if not w[j]:
            w[j] = w[(j+1)%3]*w[(j+2)%3]
    return w

def lc(x,p):
    k = 0
    while x % p == 0:
        k ^= 1
        x //= p
    if p == 2:
        return k | (((x%8)//2)<<1)
    return k | (2*(pow(x%p,(p-1)//2,p)!=1))

def selmer(A,B,ps):
    n = len(ps)+1
    rows = {}
    insert(rows,1 | (1<<n)) # The two signs agree over R.
    for p in ps:
        h = 3 if p == 2 else 2
        image = {}
        def tryx(u,v2):
            w = vals(u,v2,A,B)
            ls = [lc(z,p) for z in w]
            if not (ls[0]^ls[1]^ls[2]):
                insert(image,ls[0] | (ls[1]<<h))
        for x in (0,-A,-B):
            tryx(x,1)
        if len(image)<h:
            for v2 in ((4,1) if p==2 else (1,)):
                for t in range(14):
                    for c in (0,-A*v2,-B*v2):
                        for k in range(1,max(16,2*p)+1):
                            tryx(c+p**t*k,v2)
                            if len(image)==h: break
                        if len(image)==h: break
                    if len(image)==h: break
                if len(image)==h: break
        # E(Q_p)/2E(Q_p) has size 4 at odd p and 8 at 2.
        assert len(image)==h,(A,B,p,image)
        l = [lc(z,p) for z in [-1]+ps]
        cols = l + [x<<h for x in l]
        for m in range(1,1<<(2*h)):
            if not any((m&y).bit_count()%2 for y in image.values()):
                insert(rows,sum((((m&x).bit_count()%2)<<j) for j,x in enumerate(cols)))
    return 2*n-len(rows)-2

def gclass(z,ps):
    m = int(z<0)
    z = abs(z)
    for j,p in enumerate(ps,1):
        while z%p==0:
            z //= p
            m ^= 1<<j
    assert isqrt(z)**2 == z
    return m

def key(u,v2,A,B,ps):
    w = vals(u,v2,A,B)
    return gclass(w[0],ps) | (gclass(w[1],ps)<<(len(ps)+1))

data = {}
stats = Counter()
orders = Counter()
# Seeds: all rational points with reduced x=u/v^2, |u|<=16384, v<=24.
# The squarefree part of u divides A*B, by the monic cubic and coprimality.
for d in D:
    for K in range(2,12):
        for i in range(1,K):
            A,B = d*i,d*K
            ps = sorted(factorint(2*A*B*(B-A)))
            U = selmer(A,B,ps)
            T = torsion(A,B)
            orders[len(T)] += 1
            tb = {}
            for P in T:
                if P is not None:
                    x = F(P[0])
                    insert(tb,key(x.numerator,x.denominator,A,B,ps))
            assert len(tb)==2
            cand = []
            if U:
                sf = [1]
                for prime in factorint(A*B):
                    sf += [s*prime for s in sf]
                for s in sf:
                    for m in range(1,isqrt(16384//s)+1):
                        z = s*m*m
                        for v in range(1,25):
                            if gcd(z,v)!=1: continue
                            v2 = v*v
                            for u in ((z,-z) if A*v2<z<B*v2 else (z,)):
                                f = u*(u+A*v2)*(u+B*v2)
                                if sq(f):
                                    cand.append((max(abs(u),v2),v,u,isqrt(f)))
            basis = dict(tb)
            gens = []
            for _,v,u,y in sorted(cand):
                if insert(basis,key(u,v*v,A,B,ps)):
                    gens.append((u,y,v)) # (x,y)=(u/v^2,y/v^3)
            assert len(gens)<=U
            stats[U,len(gens)] += 1
            data[d,i,K] = (U,T,gens)
with (out/"curves.pkl").open("wb") as f:
    pickle.dump(data,f)
print("State file:",out/"curves.pkl",flush=True)
print("2-Selmer rank upper bound / independent available generators / curve count:",
      sorted((u,r,n) for (u,r),n in stats.items()))
print("Exact torsion orders:",sorted(orders.items()))
print("First curve at each positive generator count:",
      {r:next((key,value[2]) for key,value in data.items() if len(value[2])==r)
       for r in sorted(set(r for u,r in stats if r))})
```
