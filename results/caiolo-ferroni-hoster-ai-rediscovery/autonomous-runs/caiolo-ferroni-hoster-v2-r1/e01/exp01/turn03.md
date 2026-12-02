```python
from math import gcd, prod
from functools import lru_cache

def differences(vs):
    vs = list(vs)
    out = []
    while vs:
        out.append(vs[0])
        vs = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(vs,vs[1:])]
    return out

def flags(r):
    h = r-1
    stable = [s for s in range(1<<(h-1)) if not (s & (s<<1))]
    terms = []
    for t in range(1<<h):
        js = [i+1 for i in range(h) if t & (1<<i)]
        w = [0]*(h//2+1)
        for s in stable:
            if not (s&t):
                k = s.bit_count()
                w[k] += (-1)**(h-k-len(js))
        terms.append((js,tuple(w)))
    return terms

def grid(r,q,terms):
    h = r-1
    L = [1]
    for j in range(1,r):
        L.append(L[-1]*(q**j-1))
    base = tuple(v*L[h] for v in terms[0][1])
    K = []
    for js,w in terms[1:]:
        den = prod(L[j-i] for i,j in zip([0]+js,js))
        scale,rem = divmod(L[h],den)
        assert not rem
        K.append((js[0],js[-1],tuple(scale*v for v in w)))

    @lru_cache(None)
    def pref(off,X):
        a = [1]
        for j in range(h):
            a.append(a[-1]*(q**(r-off-j)*X-1))
        return a

    @lru_cache(None)
    def mat(X):
        rows = [[0]*r for _ in base]
        factors = [q**(r-j)*X-1 for j in range(h)]
        for u,j,w in K:
            fac = prod(factors[u:j])
            for row,a in zip(rows,w):
                row[u] += a*fac
        return rows

    def g(X,W):
        return tuple(v+sum(a*b for a,b in zip(row[1:],W[1:]))
                     for row,v in zip(mat(X),base))

    def deleted(X,D):
        return g(X,[a-b for a,b in zip(pref(0,X),D)])

    out = {}
    axis = range(1,h+2)
    for d in range(h):
        D = [prod(q**(d-i)-1 for i in range(j)) if j<=d else 0
             for j in range(r)]
        out["d="+str(d)] = differences(deleted(X,D) for X in axis)
    tab = [differences(deleted(U*V,pref(1,U)) for V in axis) for U in axis]
    out["large d"] = [c for col in zip(*tab) for c in differences(col)]
    pencil = []
    for X in axis:
        W = [a-(q-1)*b+(q-2)*c for a,b,c in zip(pref(0,X),pref(1,X),pref(2,X))]
        pencil.append(g(X,W))
    if q==2:
        ref = (9765,81252,78335) if r==6 else (615195,6600833,11353866,1747565)
        assert pencil[0]==tuple(L[h]*v for v in ref)
    out["pencil m=2"] = differences(pencil)
    return out

def certify(r,grids,candidate,sign):
    # z=-(Aq+B)/C. Take the remaining forward differences in q.
    A,B,C = candidate
    h = r-1
    s = h//2
    count = {}
    for key in grids[0]:
        rows = []
        for q,data in enumerate(grids,2):
            wt = [sign*(-A*q-B)**i*C**(s-i) for i in range(s+1)]
            row = [sum(a*b for a,b in zip(wt,col)) for col in data[key]]
            if min(row)<0 or row[0]<=0:
                return None
            rows.append(row)
        pos = zero = 0
        while rows:
            if min(rows[0])<0:
                return None
            pos += sum(x>0 for x in rows[0])
            zero += rows[0].count(0)
            rows = [[y-x for x,y in zip(a,b)] for a,b in zip(rows,rows[1:])]
        count[key] = (pos,zero)
    return count

for r in (6,7):
    h = r-1
    bound = r*h+1+h//2
    terms = flags(r)
    grids = [grid(r,q,terms) for q in range(2,bound+3)]
    for sign in ((-1,) if r==6 else (-1,1)):
        preferred = ([(2,-2,5),(1,-1,2),(1,0,3)] if r==6 else
                     [(1,-1,3),(2,-1,6),(1,0,3)] if sign<0 else
                     [(1,0,1),(1,-1,1),(2,0,1)])
        more = [(A,B,C) for C in range(1,17) for A in range(1,2*C+1)
                for B in range(-A,A+1) if gcd(gcd(A,B),C)==1]
        for t in dict.fromkeys(preferred+more):
            if sign<0 and not (3*t[2]<=10*t[0]<=6*t[2]):
                continue
            if sign>0 and t[0]<t[2]:
                continue
            cert = certify(r,grids,t,sign)
            if cert is not None:
                print("rank",r,"universal strict sign",sign,"at z=-(Aq+B)/C",
                      t,"q-degree bound",bound,"Newton (+,0) by region:",cert,flush=True)
                break
        else:
            print("rank",r,"no common separator found for sign",sign,flush=True)
```
