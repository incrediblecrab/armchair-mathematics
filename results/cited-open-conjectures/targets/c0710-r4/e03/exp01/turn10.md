```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt, prod
from time import monotonic
import numpy as np
from sympy import factorint, primerange

H = (0,1,4,10,11,14,17,28,32,43,47,51,52)
allS = list(combinations(H,6))
extra = {
    764:(-20384,383),1482:(-14524,271),1503:(-7876,163),1135:(-7055,607),
    751:(-6188,109),1666:(-4937,91),1487:(-4604,137),714:(-3179,37),
    1147:(-3017,27),1096:(-2692,181),1501:(-2396,53),356:(-2068,229),
    1518:(-1649,139),465:(-1496,13),1693:(-952,11),1477:(-820,13),
    269:(-731,133),179:(-731,281),526:(-688,31),1678:(-673,9),
    674:(-544,47),1265:(-401,39),1392:(-377,19),541:(-374,37),
    1190:(-311,5),64:(-238,157),1464:(-212,1),1177:(-137,1),
    1328:(-109,1),1522:(-91,8),814:(-79,9),1506:(-12,1),857:(164,43),
    841:(268,11),1357:(556,17),1043:(2203,47)}
without = [198,265,401,501,636,720,768,933,935,1222,1225,1294,1347,1548,1558,1614,1638,1684]
ids = sorted(set(extra)|set(without))
assert len(ids)==54
M = 64
primes = list(primerange(7,84))
clock = monotonic()

def tangent(S,p,n):
    if n>140:
        return None
    d,m = n-3,p*p
    assert d>=0
    F = [1]
    for s in S:
        F = [a+s*b for a,b in zip(F+[0],[0]+F)]
    U = [1]
    for k in range(1,2*n+2):
        U.append(((F[k] if k<len(F) else 0)-sum(U[j]*U[k-j] for j in range(1,k)))*pow(2,-1,m)%m)
    A = np.array([[U[k+j+3] for j in range(d)]+[-U[k+n]%m]
                  for k in range(1,n-2)],dtype=np.int64).reshape(d,d+1)
    for j in range(d):
        piv = np.flatnonzero(A[j:,j]%p)
        assert len(piv),(S,p,n,j)
        t = j+int(piv[0])
        if t!=j:
            A[[j,t]] = A[[t,j]]
        A[j,j:] = A[j,j:]*pow(int(A[j,j]),-1,m)%m
        c = A[:,j].copy()
        c[j] = 0
        A[:,j:] = (A[:,j:]-c[:,None]*A[j,j:])%m
    b = A[:,-1].tolist()+[1]
    c0,c1,h0,h1 = [sum(v*U[k+j+3] for j,v in enumerate(b))%m for k in range(n-2,n+2)]
    assert c0%p==c1%p==0 and h0%p
    B = c0//p*pow(h0,-1,p)%p
    A = (c1//p-B*h1)*pow(h0,-1,p)%p
    v = (A-sum(S)*pow(2,-1,p)*B)%p
    return (v*pow(B,-1,p)%p if B else p) if B or v else None

def local_sieve(S,p,points,remain):
    D = prod(s-S[0] for s in S[1:])
    e = tuple((-D//(s-S[0]))%p for s in S[1:])
    one = (1,)
    O = (one,())
    inv = [0]+[pow(i,-1,p) for i in range(1,p)]
    def trim(a):
        while a and not a[-1]:
            a.pop()
        return tuple(a)
    def sub(a,b):
        return trim([((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%p
                     for i in range(max(len(a),len(b)))])
    def neg(a):
        return tuple((-x)%p for x in a)
    def scale(a,c):
        return tuple(x*c%p for x in a) if c else ()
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
        return tuple(x%p for x in c)
    def qr(a,b):
        if len(a)<len(b):
            return (),a
        if len(b)==1:
            return scale(a,inv[b[0]]),()
        a = list(a)
        q = [0]*(len(a)-len(b)+1)
        for d in reversed(range(len(q))):
            c = q[d] = a.pop()*inv[b[-1]]%p
            if c:
                for i,x in enumerate(b[:-1]):
                    a[d+i] = (a[d+i]-c*x)%p
        return tuple(q),trim(a)
    def exact(a,b):
        q,r = qr(a,b)
        assert not r
        return q
    def xg(a,b):
        x,y,X,Y = one,(),(),one
        while b:
            q,r = qr(a,b)
            a,b = b,r
            x,X = X,sub(x,mul(q,X))
            y,Y = Y,sub(y,mul(q,Y))
        c = inv[a[-1]]
        return scale(a,c),scale(x,c),scale(y,c)
    f = one
    for r in e:
        f = mul(f,((-r)%p,1))
    @lru_cache(maxsize=6000)
    def plus(P,Q):
        if P==O or Q==O:
            return Q if P==O else P
        u,v = P
        w,t = Q
        if u==w and v==neg(t):
            return O
        g,a,b = xg(u,w)
        vt = sub(v,neg(t))
        if g==one:
            h,L,R = one,one,()
        else:
            h,L,R = xg(g,vt)
        U = exact(mul(u,w),mul(h,h))
        V = sub(mul(L,sub(mul(mul(a,u),t),neg(mul(mul(b,w),v)))),
                neg(mul(R,sub(mul(v,t),neg(f)))))
        V = qr(exact(V,h),U)[1]
        while len(U)>3:
            U = exact(sub(f,mul(V,V)),U)
            U = scale(U,inv[U[-1]])
            V = qr(neg(V),U)[1]
        return U,V
    def times(k,P):
        Q = O
        while k:
            if k&1:
                Q = plus(Q,P)
            k >>= 1
            if k:
                P = plus(P,P)
        return Q
    def pt(z,y):
        return ((-z%p,1),(y%p,) if y%p else ())

    yy = {i*i%p:i for i in range(p)}
    ns = next(i for i in range(2,p) if i not in yy)
    chi = np.array([0 if not i else 1 if i in yy else -1 for i in range(p)],dtype=np.int64)
    vals = [prod(z-r for r in e)%p for z in range(p)]
    c1 = p+1+sum(int(chi[fz]) for fz in vals)
    a = np.arange(p,dtype=np.int64)
    nb2 = ns*a[:,None]**2%p
    norm = np.ones((p,p),dtype=np.int64)
    for r in e:
        norm = norm*((a-r)**2-nb2)%p
    c2 = p*p+1+int(chi[norm].sum())
    assert (c1*c1+c2)%2==0
    J = (c1*c1+c2)//2-p
    assert J%16==0
    G = pt(0,D*D)
    order = J
    assert times(J,G)==O
    for l in factorint(J):
        while order%l==0 and times(order//l,G)==O:
            order //= l
    n = order//gcd(2,order)
    root = tangent(S,p,n)
    # Odd scaling projects to the 2-primary part up to automorphism.
    # An additional power of two, if needed, makes the image of M*G zero.
    ord2 = order & -order
    scalar = (J//(J & -J))*max(1,ord2//M)
    step = times(scalar,G)
    period = min(M,ord2)
    assert times(period,step)==O

    multiplicities = Counter({-s%p:1 for s in S})
    multiplicities[p] = 2
    for u,v in points:
        x = u*inv[v%p]%p if v%p else p
        multiplicities[x] += 2
    if root is not None:
        for x,k in multiplicities.items():
            capacity = 1 if x in {-s%p for s in S} else 2
            assert k<=capacity or x==root,(S,p,x,k,root)

    unsafe = set()
    def register(x,P):
        if x not in multiplicities or root is None or x==root:
            V = times(scalar,P)
            unsafe.add(V)
            unsafe.add((V[0],neg(V[1])))
    register(-S[0]%p,O)
    for z,fz in enumerate(vals):
        if fz in yy:
            x = (D*inv[z]-S[0])%p if z else p
            register(x,pt(z,yy[fz]))
    T = [O]
    for r in e[:4]:
        B = pt(r,0) if scalar%2 else O
        T += [plus(V,B) for V in T]
    multiples = [O]
    for k in range(1,period):
        multiples.append(plus(multiples[-1],step))
    # Labels t+16*m represent T_t + m*[infinity_+ - W_0].
    # The five independent mod-2 generators span modulo every 2-power.
    labels = {t+16*m for m,V in enumerate(multiples) for t,U in enumerate(T)
              if plus(U,V) in unsafe}
    result = {k for k in remain if k%(16*period) in labels}
    plus.cache_clear()
    return result,(p,J,n,root,period,len(result))

def rational_extras(S):
    pts = []
    for u,v in sorted(set(extra.values())):
        w = prod(u+s*v for s in S)
        if w>0 and isqrt(w)**2==w:
            pts.append((u,v))
    return pts

s0 = (0,1,4,14,17,32)
test,info = local_sieve(s0,11,[],set(range(16*M)))
assert not test and info[2:4]==(5,2)
print("independent one-prime certificate",s0,info,flush=True)
hist = Counter()
solved = []
left = []
for i in ids:
    if monotonic()-clock>246:
        break
    S = allS[i]
    pts = rational_extras(S)
    rem = set(range(16*M))
    used = []
    for p in primes:
        if len({s%p for s in S})!=6:
            continue
        rem2,info = local_sieve(S,p,pts,rem)
        if len(rem2)<len(rem):
            used.append(info)
        rem = rem2
        if not rem:
            break
    hist[len(rem)] += 1
    if not rem:
        solved.append(i)
    else:
        left.append((i,len(rem),sorted({j%32 for j in rem})))
    if i in (ids[0],198,1328) or len(solved)+len(left)%15==0:
        print("example",i,S,"additional x",pts,"steps (p,#J,ord(2G),zero,period,left)",used,flush=True)
print("processed",sum(hist.values()),"remaining-label counts",sorted(hist.items()))
print("additional complete point lists: indices",solved)
print("still unresolved (index,count,mod-2 masks)",left)
print("not processed",sorted(set(ids)-set(solved)-{i for i,_,_ in left}))
```
