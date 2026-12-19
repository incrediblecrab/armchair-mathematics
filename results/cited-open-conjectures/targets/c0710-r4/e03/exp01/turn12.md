```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from math import prod, isqrt
from collections import defaultdict
from time import monotonic
import numpy as np
from sympy import primerange, factorint

H = (0,1,4,10,11,14,17,28,32,43,47,51,52)
allS = list(combinations(H,6))
cases = (64,198,501,768,1347,1392,1558)  # 64 is a positive control.
limit = 2**18
clock = monotonic()

def group(S,p):
    D = prod(s-S[0] for s in S[1:])
    e = tuple(-D//(s-S[0]) for s in S[1:])
    red = (lambda a:a%p) if p else (lambda a:a)
    inv = (lambda a:pow(a,-1,p)) if p else (lambda a:Fraction(1)/a)
    def trim(a):
        while a and not a[-1]:
            a.pop()
        return tuple(a)
    def sub(a,b):
        return trim([red((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))
                     for i in range(max(len(a),len(b)))])
    def neg(a):
        return tuple(red(-x) for x in a)
    def scale(a,c):
        return tuple(red(x*c) for x in a) if c else ()
    def mul(a,b):
        if not a or not b:
            return ()
        if len(a)==1:
            return scale(b,a[0])
        if len(b)==1:
            return scale(a,b[0])
        c = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j] += x*y
        return tuple(map(red,c))
    def qr(a,b):
        if len(a)<len(b):
            return (),a
        h = inv(b[-1])
        if len(b)==1:
            return scale(a,h),()
        a = list(a)
        q = [0]*(len(a)-len(b)+1)
        for k in reversed(range(len(q))):
            c = q[k] = red(a.pop()*h)
            if c:
                for j,y in enumerate(b[:-1]):
                    a[k+j] = red(a[k+j]-c*y)
        return tuple(q),trim(a)
    def exact(a,b):
        q,r = qr(a,b)
        assert not r
        return q
    def xg(a,b):
        l,r,L,R = (1,),(),(),(1,)
        while b:
            q,rem = qr(a,b)
            a,b = b,rem
            l,L = L,sub(l,mul(q,L))
            r,R = R,sub(r,mul(q,R))
        h = inv(a[-1])
        return scale(a,h),scale(l,h),scale(r,h)
    f = (1,)
    for r in e:
        f = mul(f,(red(-r),1))
    O = ((1,),())
    @lru_cache(maxsize=6000)
    def add(P,Q):
        if P==O or Q==O:
            return Q if P==O else P
        u,v = P
        w,t = Q
        if u==w and v==neg(t):
            return O
        g,a,b = xg(u,w)
        if g==(1,):
            h,L,R = (1,),(1,),()
        else:
            h,L,R = xg(g,sub(v,neg(t)))
        U = exact(mul(u,w),mul(h,h))
        V = sub(mul(L,sub(mul(mul(a,u),t),neg(mul(mul(b,w),v)))),
                neg(mul(R,sub(mul(v,t),neg(f)))))
        V = qr(exact(V,h),U)[1]
        while len(U)>3:
            U = exact(sub(f,mul(V,V)),U)
            U = scale(U,inv(U[-1]))
            V = qr(neg(V),U)[1]
        return U,V
    def times(k,P):
        Q = O
        while k:
            if k&1:
                Q = add(Q,P)
            k >>= 1
            if k:
                P = add(P,P)
        return Q
    def pt(z,y):
        return ((red(-z),1),(red(y),) if red(y) else ())
    G = pt(0,D*D)
    T = [O]
    for r in e[:4]:
        P = pt(r,0)
        T += [add(V,P) for V in T]
    assert len(set(T))==16
    return D,e,O,G,T,pt,add,times

def filter_prime(S,p,live):
    D,e,O,G,T,pt,add,times = group(S,p)
    try:
        if sum(map(len,live))<100:
            mult = {int(k):times(int(k),G) for row in live for k in row}
            return [np.array([k for k in row if len(add(T[t],mult[int(k)])[0])<=2],
                             dtype=np.int32) for t,row in enumerate(live)]
        log = {O:0}
        V = G
        while V!=O:
            assert V not in log
            log[V] = len(log)
            V = add(V,G)
        period = len(log)
        yy = {i*i%p:i for i in range(p)}
        theta = [O]
        for z in range(p):
            y = yy.get(prod(z-r for r in e)%p)
            if y is not None:
                theta.append(pt(z,y))
                if y:
                    theta.append(pt(z,-y))
        out = []
        for t,row in enumerate(live):
            ok = np.zeros(period,dtype=bool)
            for P in theta:
                k = log.get(add(T[t],P))
                if k is not None:
                    ok[k] = True
            out.append(row[ok[row%period]])
        return out
    finally:
        add.cache_clear()

def points_over_Q(S,labels):
    D,e,O,G,T,pt,add,times = group(S,0)
    ans = []
    for t,k in labels:
        if k>40:
            continue
        U,V = add(T[t],times(k,G))
        if len(U)==3:
            continue
        assert len(U)==2
        z = -U[0]
        if not z:
            assert t==0 and k==1
            continue
        x = Fraction(D)/z-S[0]
        u,v = x.as_integer_ratio()
        F = prod(u+j*v for j in S)
        assert F>0 and (w:=isqrt(F))**2==F
        ans.append((t,k,u,v,w))
    add.cache_clear()
    return ans

@lru_cache(maxsize=512)
def sf(n):
    return int(prod(p for p,h in factorint(n).items() if h%2))

for i in cases:
    S = allS[i]
    live = [np.arange(1,limit+1,dtype=np.int32) for _ in range(16)]
    used = []
    for p in primerange(7,180):
        if len({s%p for s in S})!=6:
            continue
        live = filter_prime(S,p,live)
        n = sum(map(len,live))
        used.append((p,n))
        if n<=10 and all(not len(a) or a[-1]<=40 for a in live):
            break
    labels = [(t,int(k)) for t,a in enumerate(live) for k in a]
    points = points_over_Q(S,labels)
    print("index",i,"S",S,"sieve (p,labels remaining)",used,
          "surviving labels (torsion mask,m)",labels[:40],flush=True)
    print("exact nonbranch (mask,m,u,v,sqrt(F(u,v)))",points,flush=True)
    for _,_,u,v,w in points:
        for sign in (1,-1):
            # In the reversed orientation the 57 positions correspond to
            # -(u+56v), ..., -u. Check both without changing the branch test.
            a0 = u if sign==1 else -u-56*v
            groups = defaultdict(list)
            for j in range(57):
                n = a0+j*v
                if n>0:
                    groups[sf(n)].append(j)
            top = max(map(len,groups.values()),default=0)
            hits = S if sign==1 else tuple(56-j for j in S)
            print(" orientation",sign,"largest group",top,"realizes six",
                  any(set(hits)<=set(J) for J in groups.values()))
            for d,J in groups.items():
                if len(J)>=13:
                    a,q = d*a0,d*v
                    actual = [j for j in range(57) if a+j*q>=0 and isqrt(a+j*q)**2==a+j*q]
                    print("COUNTEREXAMPLE",(57,q,a),actual,[isqrt(a+j*q) for j in actual])
    print("elapsed",round(monotonic()-clock,1),flush=True)
```
