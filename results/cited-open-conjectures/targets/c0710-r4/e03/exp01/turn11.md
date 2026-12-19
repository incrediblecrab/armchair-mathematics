```python
from itertools import combinations
from functools import lru_cache, reduce
from operator import xor
from math import gcd, isqrt, prod
from collections import Counter
from time import monotonic
import numpy as np
from sympy import primerange, factorint

H = (0,1,4,10,11,14,17,28,32,43,47,51,52)
allS = list(combinations(H,6))
cases = [198,501,768,1347,1392,1558]
M = 64
clock = monotonic()

class BadChart(Exception):
    pass

def jac(e,p,m):
    O = ((1,),())
    def trim(a):
        while a and not a[-1]:
            a.pop()
        return tuple(a)
    def sub(a,b):
        return trim([((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%m
                     for i in range(max(len(a),len(b)))])
    def neg(a):
        return tuple(-v%m for v in a)
    def sc(a,v):
        return trim([v*x%m for x in a])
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
        return trim([v%m for v in c])
    def qr(a,b):
        assert b
        if not b[-1]%p:
            raise BadChart()
        if len(a)<len(b):
            return (),a
        h = pow(b[-1],-1,m)
        if len(b)==1:
            return sc(a,h),()
        a = list(a)
        q = [0]*(len(a)-len(b)+1)
        for k in reversed(range(len(q))):
            c = q[k] = a.pop()*h%m
            if c:
                for j,y in enumerate(b[:-1]):
                    a[k+j] = (a[k+j]-c*y)%m
        return trim(q),trim(a)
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
        if not a or not a[-1]%p:
            raise BadChart()
        h = pow(a[-1],-1,m)
        return sc(a,h),sc(l,h),sc(r,h)
    f = (1,)
    for a in e:
        f = mul(f,(-a%m,1))
    @lru_cache(maxsize=6000)
    def plus(P,Q):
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
            # Only use a stable, finite degree-two output chart in lifts.
            if m!=p and len(U)==5 and (len(V)!=4 or not V[-1]%p):
                raise BadChart()
            U = exact(sub(f,mul(V,V)),U)
            if not U[-1]%p:
                raise BadChart()
            U = sc(U,pow(U[-1],-1,m))
            V = qr(neg(V),U)[1]
        return U,V
    def times(k,P):
        Q = O
        for bit in bin(k)[2:]:
            Q = plus(Q,Q)
            if bit=="1":
                Q = plus(Q,P)
        return Q
    def pt(z,y):
        return ((-z%m,1),(y%m,) if y%m else ())
    return O,pt,plus,times,xg,qr,mul,sc,neg

def tangent_z(e,D,p,order):
    # Compare kG and (k+order)G in a smooth degree-two Mumford chart.
    # If u changes by p*h, dz_i/p = -h(z_i)/u'(z_i).
    # Sum H(z_i)/u'(z_i) equals the linear coefficient of H mod u.
    m = p*p
    O,pt,add,times,*_ = jac(e,p,m)
    _,_,fieldadd,_,xg,qr,mul,sc,_ = jac(e,p,p)
    G = pt(0,D*D)
    try:
        for k in range(3,30):
            try:
                u,v = times(k,G)
                U,V = times(k+order,G)
            except BadChart:
                continue
            if len(u)!=3 or len(U)!=3:
                continue
            f = tuple(i%p for i in u)
            assert all((i-j)%p==0 for i,j in zip(u,U))
            assert all(((v[j] if j<len(v) else 0)-(V[j] if j<len(V) else 0))%p==0
                       for j in range(max(len(v),len(V))))
            if (f[1]*f[1]-4*f[0])%p==0:
                continue
            g,a,b = xg(sc(v,2),f)
            if g!=(1,):
                continue
            h = sc(tuple((i-j)//p for i,j in zip(u,U)),1)
            rem = qr(mul(h,a),f)[1]
            zrem = qr(mul((0,1),rem),f)[1]
            A = rem[1] if len(rem)>1 else 0
            B = zrem[1] if len(zrem)>1 else 0
            if not (A or B):
                return None
            return B*pow(A,-1,p)%p if A else p
        return None
    finally:
        add.cache_clear()
        fieldadd.cache_clear()

def raw(S):
    D = prod(s-S[0] for s in S[1:])
    e = tuple(-D//(s-S[0]) for s in S[1:])
    br = [tuple(r-s if s!=r else prod(r-a for a in e if a!=r) for s in e) for r in e]
    return D,e,br,br[:4]+[tuple(-r for r in e)]

def masks(g):
    a = [0]
    for b in g:
        a += [x^b for x in a]
    return a

def real_masks(e,br,g):
    def signs(t):
        return sum((n<0)<<j for j,n in enumerate(t))
    I = {0} | {signs(t) for t in br}
    for r in e:
        m = sum((a>r)<<j for j,a in enumerate(e))
        if not m.bit_count()%2:
            I.add(m)
    return {i for i,x in enumerate(masks([signs(t) for t in g])) if x in I}

def sieve(S,p,extras,remain,check=False):
    D,e,br,gens = raw(S)
    O,pt,plus,times,_,_,_,_,neg = jac(e,p,p)
    yy = {i*i%p:i for i in range(p)}
    def loc(v):
        assert all(a%p for a in v)
        return sum((a%p not in yy)<<j for j,a in enumerate(v))
    ids = masks([loc(v) for v in gens])
    active = {ids[k%32] for k in remain}
    rz = [r%p for r in e]
    known = Counter({p:1,0:2})
    for r in rz:
        known[r] += 1
    for u,v in extras:
        den = (u+S[0]*v)%p
        z = D*v*pow(den,-1,p)%p if den else p
        known[z] += 2
    pts = []
    if 0 in active:
        pts.append((p,O,0))
    c1 = 1
    for z in range(p):
        f = prod(z-r for r in rz)%p
        if f not in yy:
            continue
        c1 += 1 if not f else 2
        l = loc(br[rz.index(z)]) if not f else loc(tuple(z-r for r in rz))
        if l in active:
            pts.append((z,pt(z,yy[f]),l))
    # Count C(F_p^2) using chi_{p^2}(w)=chi_p(Norm(w)).
    ns = next(i for i in range(2,p) if i not in yy)
    c = np.arange(p,dtype=np.int64)
    b2 = ns*c[:,None]**2%p
    norm = np.ones((p,p),dtype=np.int64)
    for r in rz:
        norm = norm*((c-r)**2-b2)%p
    chi = np.array([0 if not i else 1 if i in yy else -1 for i in range(p)])
    c2 = p*p+1+int(chi[norm].sum())
    J = (c1*c1+c2)//2-p
    assert (c1*c1+c2)%2==0 and J%16==0
    G = pt(0,D*D)
    order = J
    assert times(J,G)==O
    for l in factorint(J):
        while order%l==0 and times(order//l,G)==O:
            order //= l
    root = tangent_z(e,D,p,order)
    root_x = (None if root is None else -S[0]%p if root==p else
              p if not root else (D*pow(root,-1,p)-S[0])%p)
    if root is not None:
        assert all(k<=(1 if z==p or z in rz else 2) or z==root for z,k in known.items())
    period = min(M,order & -order)
    scalar = (J//(J & -J))*max(1,(order & -order)//M)
    step = times(scalar,G)
    assert times(period,step)==O
    T = [O]
    for r in rz[:4]:
        P = pt(r,0) if scalar%2 else O
        T += [plus(V,P) for V in T]
    multiples = [O]
    for j in range(1,period):
        multiples.append(plus(multiples[-1],step))
    unsafe = set()
    for z,P,l in pts:
        if root is None or z==root or z not in known:
            Q = times(scalar,P)
            unsafe.add((l,Q))
            unsafe.add((l,(Q[0],neg(Q[1]))))
    new = {k for k in remain
           if (ids[k%32],plus(T[k%16],multiples[(k//16)%period])) in unsafe}
    plus.cache_clear()
    return new,(p,J,order,root_x,period,len(new))

for S,p,z in [((0,1,4,14,17,32),11,2),((0,11,14,17,32,47),13,0),
              ((0,11,14,17,32,47),19,3),((11,14,17,32,47,52),17,1)]:
    _,info = sieve(S,p,[],set(range(32)))
    print("stable-chart cross-check",S,info,flush=True)
    assert info[3]==z
state = {}
history = {}
for i in cases:
    S = allS[i]
    _,e,br,g = raw(S)
    real = real_masks(e,br,g)
    state[i] = {k for k in range(16*M) if k%32 in real}
    history[i] = []
for p in primerange(7,510):
    if monotonic()-clock>244 or not any(state.values()):
        break
    for i in cases:
        S = allS[i]
        if not state[i] or len({s%p for s in S})!=6:
            continue
        pts = [(-377,19)] if i==1392 else []
        r,info = sieve(S,p,pts,state[i])
        if len(r)<len(state[i]):
            history[i].append(info)
        state[i] = r
        if not r:
            print("completed",i,S,"last certificate",info,flush=True)
    if p in (83,149,251,401):
        print("through",p,"remaining",{i:len(r) for i,r in state.items()},flush=True)
print("steps (p,#J,ord(G),differential zero x,period,remaining)")
for i in cases:
    print(i,allS[i],history[i],"final labels",sorted(state[i])[:120])
```
