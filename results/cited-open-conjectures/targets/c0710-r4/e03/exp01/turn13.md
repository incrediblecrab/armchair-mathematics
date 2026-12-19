```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, prod, isqrt
from time import monotonic
import numpy as np
from sympy import primerange, factorint

H = (0,1,4,10,11,14,17,28,32,43,47,51,52)
allS = list(combinations(H,6))
cases = (198,501,768,1347,1392,1558)
clock = monotonic()

def finite(S,p):
    D = prod(s-S[0] for s in S[1:])
    e = tuple((-D//(s-S[0]))%p for s in S[1:])
    def trim(a):
        while a and not a[-1]:
            a.pop()
        return tuple(a)
    def sub(a,b):
        return trim([((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%p
                     for i in range(max(len(a),len(b)))])
    def neg(a):
        return tuple(-x%p for x in a)
    def sc(a,c):
        return tuple(x*c%p for x in a) if c else ()
    def mul(a,b):
        if not a or not b:
            return ()
        if len(a)==1:
            return sc(b,a[0])
        if len(b)==1:
            return sc(a,b[0])
        c = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j] += x*y
        return tuple(x%p for x in c)
    def qr(a,b):
        if len(a)<len(b):
            return (),a
        h = pow(b[-1],-1,p)
        if len(b)==1:
            return sc(a,h),()
        a = list(a)
        q = [0]*(len(a)-len(b)+1)
        for k in reversed(range(len(q))):
            c = q[k] = a.pop()*h%p
            if c:
                for j,y in enumerate(b[:-1]):
                    a[k+j] = (a[k+j]-c*y)%p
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
        h = pow(a[-1],-1,p)
        return sc(a,h),sc(l,h),sc(r,h)
    f = (1,)
    for r in e:
        f = mul(f,(-r%p,1))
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
        h,L,R = ((1,),(1,),()) if g==(1,) else xg(g,sub(v,neg(t)))
        U = exact(mul(u,w),mul(h,h))
        V = sub(mul(L,sub(mul(mul(a,u),t),neg(mul(mul(b,w),v)))),
                neg(mul(R,sub(mul(v,t),neg(f)))))
        V = qr(exact(V,h),U)[1]
        while len(U)>3:
            U = exact(sub(f,mul(V,V)),U)
            U = sc(U,pow(U[-1],-1,p))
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
        return ((-z%p,1),(y%p,) if y%p else ())
    G = pt(0,D*D)
    T = [O]
    for r in e[:4]:
        P = pt(r,0)
        T += [add(V,P) for V in T]
    roots = {j*j%p:j for j in range(p)}
    pts = [(p,O)]
    for z in range(p):
        a = prod(z-r for r in e)%p
        if a in roots:
            x = (D*pow(z,-1,p)-S[0])%p if z else p
            pts.append((x,pt(z,roots[a])))
            if a:
                pts.append((x,pt(z,-roots[a])))
    pts[0] = (-S[0]%p,O)
    ns = next(i for i in range(2,p) if i not in roots)
    c = np.arange(p,dtype=np.int64)
    b2 = ns*c[:,None]**2%p
    norm = np.ones((p,p),dtype=np.int64)
    for r in e:
        norm = norm*((c-r)**2-b2)%p
    chi = np.array([0 if not i else 1 if i in roots else -1 for i in range(p)])
    c2 = p*p+1+int(chi[norm].sum())
    assert (len(pts)**2+c2)%2==0
    J = (len(pts)**2+c2)//2-p
    assert len(set(T))==16 and J%16==0
    # Four independent rational 2-torsion points imply exp(J(F_p)) | #J/8.
    exponent_bound = J//8
    order = exponent_bound
    assert times(order,G)==O
    for l in factorint(order):
        while order%l==0 and times(order//l,G)==O:
            order //= l
    return O,G,T,pts,J,order,add,times

def tangent(S,p,n):
    if n>205:
        return None
    d,m = n-3,p*p
    assert d>=0
    F = [1]
    for s in S:
        F = [a+s*b for a,b in zip(F+[0],[0]+F)]
    U = [1]
    inv2 = pow(2,-1,m)
    for k in range(1,2*n+2):
        U.append(((F[k] if k<len(F) else 0)-
                  sum(U[i]*U[k-i] for i in range(1,k)))*inv2%m)
    A = np.array([[U[k+j+3] for j in range(d)]+[-U[k+n]%m]
                  for k in range(1,n-2)],dtype=np.int64).reshape(d,d+1)
    for j in range(d):
        piv = np.flatnonzero(A[j:,j]%p)
        if not len(piv):
            return None
        t = j+int(piv[0])
        if t!=j:
            A[[j,t]] = A[[t,j]]
        A[j,j:] = A[j,j:]*pow(int(A[j,j]),-1,m)%m
        c = A[:,j].copy()
        c[j] = 0
        A[:,j:] = (A[:,j:]-c[:,None]*A[j,j:])%m
    b = A[:,-1].tolist()+[1]
    c0,c1,h0,h1 = [sum(v*U[k+j+3] for j,v in enumerate(b))%m
                    for k in range(n-2,n+2)]
    assert c0%p==c1%p==0 and h0%p
    B = c0//p*pow(h0,-1,p)%p
    A = (c1//p-B*h1)*pow(h0,-1,p)%p
    v = (A-sum(S)*pow(2,-1,p)*B)%p
    return (v*pow(B,-1,p)%p if B else p) if B or v else None

def vp(n,l):
    k = 0
    while n%l==0:
        n //= l
        k += 1
    return k

def certify(i):
    S = allS[i]
    extras = [(-377,19)] if i==1392 else []
    for u,v in extras:
        F = prod(u+s*v for s in S)
        assert F>0 and isqrt(F)**2==F
    info = {}
    good = [p for p in primerange(7,198) if len({s%p for s in S})==6]
    for p in good:
        data = finite(S,p)
        info[p] = data[4:6]
        data[-2].cache_clear()
    # For each odd l used, certify no rational l-torsion and certify
    # G not in l*J(Q) by two reductions. Together with rank one this
    # proves surjectivity of <T,G> modulo l, hence modulo every l-power.
    M = 64
    witnesses = []
    for l,h in [(3,2),(5,1),(7,1),(11,1)]:
        a = next((p for p,(J,o) in info.items() if p!=l and J%l),None)
        b = next((p for p,(J,o) in info.items() if p!=l and
                  vp(J,l)==vp(o,l)>0),None)
        if a and b:
            M *= l**h
            witnesses.append((l,a,b))
    # Labels T_t+kG cover J(Q)/M, without assuming G is a primitive generator.
    live = np.ones((16,M),dtype=bool)
    history = []
    for p in good:
        O,G,T,pts,J,o,add,times = finite(S,p)
        try:
            E = J//8
            c = E//gcd(E,M)
            assert c*M%E==0
            root = tangent(S,p,o//gcd(o,2))
            known = Counter({-s%p:1 for s in S})
            known[p] = 2
            for u,v in extras:
                x = u*pow(v,-1,p)%p if v%p else p
                known[x] += 2
            all_disks = Counter(x for x,P in pts)
            if root is not None:
                assert all(x==root or k<=all_disks[x] for x,k in known.items())
            unsafe = {times(c,P) for x,P in pts if
                      root is None or x==root or x not in known}
            step = times(c,G)
            period = o//gcd(c,o)
            assert M%period==0
            logs = {O:0}
            V = step
            for k in range(1,period):
                assert V not in logs
                logs[V] = k
                V = add(V,step)
            assert V==O
            ok = np.zeros((16,period),dtype=bool)
            for t,U in enumerate(T):
                U = U if c%2 else O
                for V in unsafe:
                    k = logs.get(add(U,V))
                    if k is not None:
                        ok[t,k] = True
            before = int(live.sum())
            live.reshape(16,M//period,period)[:] &= ok[:,None,:]
            after = int(live.sum())
            if after<before:
                history.append((p,J,o,root,period,after))
            if not after:
                break
        finally:
            add.cache_clear()
    tt,kk = np.nonzero(live)
    print("index",i,"S",S,"M",M,"odd saturation (l,torsion-free prime,nondivisibility prime)",
          witnesses,"steps (p,#J,ord(G),zero_x,period,left)",history,
          "left",len(tt),"first labels",list(zip(tt.tolist(),kk.tolist()))[:10],flush=True)
    return not len(tt)

assert tangent((0,1,4,14,17,32),11,5)==2
solved = []
for i in cases:
    if monotonic()-clock>246:
        break
    if certify(i):
        solved.append(i)
print("new complete indices",solved,"total complete rank-one lists",381+len(solved),
      "elapsed",round(monotonic()-clock,1))
```
