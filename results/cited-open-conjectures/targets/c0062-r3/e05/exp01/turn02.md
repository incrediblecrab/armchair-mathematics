```python
from functools import cache
from itertools import product
from collections import Counter
from math import comb, factorial
from time import monotonic
import numpy as np

@cache
def parts(n, m):
    if not n:
        return ((),)
    return tuple((i,) + z for i in range(min(n, m), 0, -1)
                 for z in parts(n-i, i))

@cache
def dom(x, y):
    return sum(x) == sum(y) and all(sum(x[:j]) >= sum(y[:j])
                                     for j in range(1, len(y)+1))

@cache
def steps(x, m):
    return tuple(tuple(i for i in y if i) for y in
                 product(*(range(v, w+1) for v, w in zip(x[1:]+(0,), x)))
                 if sum(y) == sum(x)-m)

@cache
def factors(x, y):
    z = Counter()
    for i, v in enumerate(y):
        if v == x[i]:
            continue
        for c in range(1, v+1):
            l = sum(w >= c for w in y[i+1:])
            if sum(w >= c for w in x[i+1:]) != l:
                continue
            a, A = v-c, x[i]-c
            for key, sign in (((a,l+1),1), ((A+1,l),1),
                              ((a+1,l),-1), ((A,l+1),-1)):
                z[key] += sign
    return tuple((a,b,e) for (a,b),e in z.items() if e)

def trim(v):
    while v and not v[-1]:
        v.pop()
    return tuple(v)

def add(v, w, sign=1):
    r = list(v) + [0]*max(0, len(w)-len(v))
    for j,b in enumerate(w):
        r[j] += sign*b
    return trim(r)

def mul(v, w):
    if not v or not w:
        return ()
    r = [0]*(len(v)+len(w)-1)
    for i,a in enumerate(v):
        for j,b in enumerate(w):
            r[i+j] += a*b
    return trim(r)

@cache
def hl(x, y):
    if x == y:
        return (1,)
    if not dom(x,y):
        return ()
    out = ()
    for v in steps(x,y[0]):
        g = hl(v,y[1:])
        if not g:
            continue
        for a,b,e in factors(x,v):
            if a == 0:
                assert e > 0
                for _ in range(e):
                    g = add(g,(0,)*b+g,-1)
        out = add(out,g)
    return out

def inverse_columns(P):
    inv = {}
    for mu in P:
        col = {}
        for x in P:
            if x == mu:
                col[x] = (1,)
            elif dom(x,mu):
                w = ()
                for y,v in col.items():
                    if dom(x,y):
                        w = add(w,mul(hl(x,y),v),-1)
                if w:
                    col[x] = w
        inv[mu] = col
    return inv

def integral_monomials(lam, down):
    n = sum(lam)
    Q = sum(comb(w,2) for w in lam)
    T = n + sum(i*w for i,w in enumerate(lam))
    # Integral monomial t-degree <= T, q-degree <= Q. Cauchy on
    # |q|=|t|=1/2 bounds each digit by n! * 9^Q * 2^(n+Q+T).
    bits = 8*((4+n+5*Q+T+factorial(n).bit_length()+7)//8)
    width = bits*(T+1)*(Q+1)
    mask = (1<<width)-1
    half = 1<<(bits-1)
    bias = (mask//((1<<bits)-1))*half
    def times(v,a,b,e):
        g = bits*(a*(T+1)+b)
        assert g > 0
        if e > 0:
            for _ in range(e):
                v = (v-(v<<g)) & mask
        else:
            for _ in range(-e):
                j = g
                while j < width:
                    v = (v+(v<<j)) & mask
                    j *= 2
        return v
    @cache
    def mac(x,y):
        if x == y:
            return 1
        if not dom(x,y):
            return 0
        out = 0
        for v in steps(x,y[0]):
            g = mac(v,y[1:])
            if g:
                for a,b,e in factors(x,v):
                    g = times(g,a,b,e)
                out += g
        return out & mask
    hooks = [(w-c,1+sum(v >= c for v in lam[i+1:]))
             for i,w in enumerate(lam) for c in range(1,w+1)]
    J, bounds = {}, {}
    step = bits//8
    for x in down:
        V = mac(lam,x)
        for a,b in hooks:
            V = times(V,a,b,1)
        raw = ((V+bias)&mask).to_bytes(width//8,"little")
        f = [int.from_bytes(raw[j:j+step],"little")-half
             for j in range(0,len(raw),step)]
        bounds[x] = max(map(abs,f))
        J[x] = np.array(f,dtype=np.int64 if bounds[x]<2**62 else object).reshape(Q+1,T+1)
    mac.cache_clear()
    return J,bounds

def coordinate(J,bounds,col):
    terms = [(x,w) for x,w in col.items() if x in J]
    Q1,B = J[terms[0][0]].shape
    cap = sum(bounds[x]*sum(map(abs,w)) for x,w in terms)
    F = np.zeros((Q1,B+max(len(w) for x,w in terms)-1),
                 dtype=np.int64 if cap < 2**62 else object)
    for x,w in terms:
        for j,c in enumerate(w):
            if c:
                src = J[x] if F.dtype != object else J[x].astype(object,copy=False)
                F[:,j:j+B] += c*src
    support = np.flatnonzero(np.any(F != 0,axis=0))
    assert len(support)
    return F[:,:int(support[-1])+1]

def certify(lam,mu,F,stats):
    n = sum(lam)
    Q,T = (v-1 for v in F.shape)
    L = max(0,T-n)
    bound = max(abs(int(F.min())),abs(int(F.max())))
    p = 0
    for j in range(n):
        weights = [comb(b,j) for b in range(T+1)]
        dtype = np.int64 if sum(weights)*bound < 2**62 else object
        if np.any((F @ np.array(weights,dtype=dtype)) != 0):
            p = n-1-j
            break
    K = max(n,L+2*p+2)
    def samples(keys,force_object=False):
        keys = np.asarray(keys,dtype=np.int64)
        dtype = object if force_object or (Q+1)*bound >= 2**61 else np.int64
        C = np.zeros((len(keys),Q*int(keys.max())+L+n+1),dtype=dtype)
        rr = np.arange(len(keys))[:,None]
        for a,row in enumerate(F):
            b = np.flatnonzero(row)
            if len(b):
                C[rr,a*keys[:,None]+b] += np.asarray(row[b],dtype=dtype)
        for _ in range(n):
            np.cumsum(C,axis=1,out=C)
        # The int64 recurrence is valid modulo 2^64. Under this bound,
        # multiplying its signed reconstruction by (1-t)^n cannot differ
        # from the exact numerator by a nonzero multiple of 2^64.
        if dtype != object and (int(C.min()) < -(1<<(62-n)) or int(C.max()) > 1<<(62-n)):
            return samples(keys,True)
        assert not np.any(C[rr,Q*keys[:,None]+L+np.arange(1,n+1)])
        if int(C.min()) < 0:
            row,d = map(int,np.argwhere(C<0)[0])
            raise ArithmeticError(("candidate",lam,mu,int(keys[row]),d,int(C[row,d])))
        return C
    C = samples(np.arange(1,K+1))
    # Exact divisibility for k=1,...,n implies it for every k:
    # each t-derivative of F(t^k,t) at 1 of order j<n has degree <=j in k.
    # Thus for d=Qk+s the bulk polynomial in s vanishes identically
    # (zero for every s>L). For k>L the finite part there is independent of k.
    stats["exterior certificates"] += 1
    stats["small interior points"] += Q*L*(L+1)//2
    stats["initial lines"] += Q*(L+1)
    stats["initial quadrants"] += Q
    stats["max L"] = max(stats["max L"],L)
    stats["max p"] = max(stats["max p"],p)
    if not Q:
        stats["certified pairs"] += 1
        return
    I = np.arange(Q)
    o = np.arange(L+1)
    k = np.arange(L+1,L+p+2)[:,None,None]
    V = C[k-1,k*I[None,:,None]+o]
    badlines = np.zeros((Q,L+1),dtype=bool)
    for u in range(p+1):
        badlines |= V[0] < 0
        if u < p:
            V = np.diff(V,axis=0)
    s = np.arange(L+1,L+p+2)[:,None,None]
    r = np.arange(p+1)[None,:,None]
    k = s+r+1
    G = C[k-1,k*I+s]
    badquadrants = np.zeros(Q,dtype=bool)
    # Total degree <=p, so only differences of combined order <=p
    # are needed. The int64 bound above also makes these differences exact.
    for u in range(p+1):
        V = G[0]
        for v in range(p+1-u):
            badquadrants |= V[0] < 0
            if v < p-u:
                V = np.diff(V,axis=0)
        if u < p:
            G = np.diff(G,axis=0)
    stats["initial lines needing peel"] += int(badlines.sum())
    stats["initial quadrants needing peel"] += int(badquadrants.sum())
    @cache
    def extra(k):
        return samples([k])[0]
    def val(i,s,r):
        k = s+r+1
        return int((C[k-1] if k <= K else extra(k))[i*k+s])
    def goodline(v):
        while v:
            if v[0] < 0:
                return False
            v = [b-a for a,b in zip(v,v[1:])]
        return True
    def line(fun):
        for h in range(65):
            if goodline([fun(h+j) for j in range(p+1)]):
                stats["points peeled on lines"] += h
                return True
        return False
    failures = []
    for i,s0 in np.argwhere(badlines):
        i,s0 = int(i),int(s0)
        if not line(lambda h: val(i,s0,L-s0+h)):
            failures.append(("line",i,s0))
    for i in map(int,np.flatnonzero(badquadrants)):
        S,R = L+1,0
        for h in range(1,65):
            if not line(lambda j:val(i,S,R+j)):
                failures.append(("s boundary",i,S,R))
            S += 1
            if not line(lambda j:val(i,S+j,R)):
                failures.append(("r boundary",i,S,R))
            R += 1
            G = [[val(i,S+u,R+v) for v in range(p+1)] for u in range(p+1)]
            ok = True
            for u in range(p+1):
                if not goodline(G[0][:p+1-u]):
                    ok = False
                    break
                G = [[b-a for a,b in zip(A,B)] for A,B in zip(G,G[1:])]
            if ok:
                stats["quadrant peels"] += h
                break
        else:
            failures.append(("quadrant",i))
    if failures:
        print("UNRESOLVED",lam,mu,failures[:10],flush=True)
        stats["unresolved pairs"] += 1
    else:
        stats["certified pairs"] += 1

start = monotonic()
for n in (10,11,12):
    P = sorted(parts(n,n))
    inv = inverse_columns(P)
    stats = Counter()
    for idx,lam in enumerate(P):
        if len(lam)==1:
            continue
        down = [x for x in P if dom(lam,x)]
        J,bounds = integral_monomials(lam,down)
        for mu in down:
            certify(lam,mu,coordinate(J,bounds,inv[mu]),stats)
        if (idx+1)%15 == 0:
            print("progress",n,idx+1,lam,stats["certified pairs"],
                  "seconds",round(monotonic()-start,1),flush=True)
    print("SIZE",n,dict(stats),"seconds",round(monotonic()-start,1),flush=True)
```
