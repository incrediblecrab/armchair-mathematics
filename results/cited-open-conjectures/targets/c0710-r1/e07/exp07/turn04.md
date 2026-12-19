```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import gcd, isqrt
import numpy as np
from sympy import factorint

def sq(x):
    return x >= 0 and isqrt(x)**2 == x

def put(rows, x):
    while x:
        k = x.bit_length()-1
        if k not in rows:
            rows[k] = x
            return True
        x ^= rows[k]
    return False

def span(vectors):
    s = {0}
    for v in vectors:
        s |= {x^v for x in s}
    return s

def vals(u, v2, A, B):
    w = [u, u+A*v2, u+B*v2]
    for j in range(3):
        if w[j] == 0:
            w[j] = w[(j+1)%3]*w[(j+2)%3]
    return w

def lc(x, p):
    b = 0
    while x%p == 0:
        b ^= 1
        x //= p
    if p == 2:
        return b | ((x%8//2)<<1)
    return b | (2*int(pow(x%p,(p-1)//2,p) != 1))

def selmer(A, B, ps):
    n = len(ps)+1
    rows = {}
    put(rows, 1 | (1<<n))
    for p in ps:
        h = 3 if p == 2 else 2
        image = {}
        def tryx(u,v2):
            a,b,c = (lc(z,p) for z in vals(u,v2,A,B))
            if not (a^b^c):
                put(image, a | (b<<h))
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
        assert len(image)==h
        l = [lc(z,p) for z in [-1]+ps]
        cols = l+[x<<h for x in l]
        for m in range(1,1<<(2*h)):
            if all((m&y).bit_count()%2==0 for y in image.values()):
                put(rows,sum((((m&x).bit_count()%2)<<j) for j,x in enumerate(cols)))
    null = []
    for j in range(2*n):
        if j in rows: continue
        x = 1<<j
        for k,r in sorted(rows.items()):
            if (r&x).bit_count()%2: x |= 1<<k
        null.append(x)
    return span(null)

def gclass(z,ps):
    b = int(z<0)
    z = abs(z)
    for j,p in enumerate(ps,1):
        while z%p==0:
            b ^= 1<<j
            z //= p
    assert sq(z)
    return b

def key(u,v,A,B,ps):
    x,y,_ = vals(u,v*v,A,B)
    return gclass(x,ps) | (gclass(y,ps)<<(len(ps)+1))

def seedscan(A,B,ps,basis):
    sf = [1]
    for l in factorint(A*B):
        sf += [s*l for s in sf]
    c = []
    for s in sf:
        for m in range(1,isqrt(16384//s)+1):
            z = s*m*m
            for v in range(1,25):
                if gcd(z,v)>1: continue
                v2 = v*v
                for u in ((z,-z) if A*v2<z<B*v2 else (z,)):
                    f = u*(u+A*v2)*(u+B*v2)
                    if sq(f): c.append((max(z,v2),v,u,isqrt(f)))
    return [(u,y,v) for _,v,u,y in sorted(c) if put(basis,key(u,v,A,B,ps))]

def decode(b,ps):
    x = -1 if b&1 else 1
    for j,p in enumerate(ps,1):
        if b&(1<<j): x *= p
    return x

@lru_cache(None)
def base(S,T,h):
    # A small point on S*U^2 + h*V^2 = T*W^2.
    best = None
    for V in range(1,33):
        for U in range(33):
            a = S*U*U+h*V*V
            if a%T or not sq(a//T): continue
            W = isqrt(a//T)
            if gcd(gcd(U,V),W)!=1: continue
            score = max(abs(S*U), abs(T*U), abs(2*T*W), abs(S*V), abs(T*V))
            pt = (score,U,V,W)
            if best is None or pt<best: best=pt
    return best

H = 384
ss = np.arange(-H,H+1,dtype=np.int64)
primes = (7,11,13,17,19,23,29,31,37,41,43,47)
qr = {p:np.array([j in {k*k%p for k in range(p)} for j in range(p)]) for p in primes}

def quartics(z0, tor, A, B, ps):
    n = len(ps)+1
    shifts = (0,A,B)
    opts = []
    for tclass in tor:
        z = z0^tclass
        a,b = z%2**n,z>>n
        C = tuple(decode(k,ps) for k in (a,b,a^b))
        for j,k,l in permutations(range(3)):
            S,T,L = C[j],C[k],C[l]
            h = shifts[k]-shifts[j]
            pt = base(S,T,h)
            if pt is None: continue
            _,U,V,W = pt
            # With direction (s,t) the conic parametrization gives
            # U'/V'=(a*t^2+b*s*t+c*s^2)/(m*t^2+n0*s^2).
            cf = (-S*U,2*T*W,-T*U,V*S,-V*T)
            g = gcd(*cf)
            cf = tuple(x//g for x in cf)
            h2 = shifts[l]-shifts[j]
            height = abs(L)*(abs(S)*max(map(abs,cf[:3]))**2+
                             abs(h2)*max(map(abs,cf[3:]))**2)
            opts.append((height,z,j,S,L,h2,cf))
    return sorted(set(opts))

def search_quartic(opt,A,B,ps):
    _,z,j,S,L,h,cf = opt
    a,b,c,m,n = cf
    masks = []
    for p in primes:
        t = np.arange(p,dtype=np.int64)[:,None]
        s = (ss%p)[None,:]
        u = ((a%p)*t*t+(b%p)*s*t+(c%p)*s*s)%p
        v = ((m%p)*t*t+(n%p)*s*s)%p
        ok = qr[p][((L%p)*((S%p)*u*u+(h%p)*v*v))%p]
        if not ok.all(): masks.append((p,ok))
    hits = set()
    for t in range(H+1):
        if t==0:
            dirs = (1,)
        else:
            ok = np.ones(2*H+1,dtype=bool)
            for p,mask in masks: ok &= mask[t%p]
            dirs = ss[ok].tolist()
        for s in dirs:
            if gcd(s,t)!=1: continue
            u = a*t*t+b*s*t+c*s*s
            v = m*t*t+n*s*s
            if not v or not sq(L*(S*u*u+h*v*v)): continue
            g = gcd(u,v)
            u,v = u//g,abs(v//g)
            # Reduce x to lowest terms; its denominator on this integral
            # monic Weierstrass equation must itself be a square.
            x = S*u*u-(0,A,B)[j]*v*v
            g = gcd(x,v*v)
            x,den = x//g,v*v//g
            assert sq(den)
            v = isqrt(den)
            f = x*(x+A*den)*(x+B*den)
            if not f: continue
            assert sq(f) and key(x,v,A,B,ps)==z
            hits.add((max(abs(x),den),v,x,isqrt(f)))
    if hits:
        _,v,u,y = min(hits)
        return (u,y,v)

before = Counter()
after = Counter()
extra = {}
unresolved = {}
nquartic = 0
for d in range(1,31):
    if any(d%(j*j)==0 for j in range(2,isqrt(d)+1)): continue
    for K in range(2,12):
        for i in range(1,K):
            A,B = d*i,d*K
            ps = sorted(factorint(2*A*B*(B-A)))
            sel = selmer(A,B,ps)
            U = len(sel).bit_length()-3
            basis = {}
            tx = [0,-A,-B]+([isqrt(A*B)] if sq(A) and sq(B) else [])
            for x in tx: put(basis,key(x,1,A,B,ps))
            tor = span(basis.values())
            assert len(tor)==4 and tor<=sel
            raw = seedscan(A,B,ps,basis) if U else []
            before[U,len(raw)] += 1
            added = []
            if len(raw)<U:
                for z in sorted(sel):
                    if z!=min(z^t for t in tor) or z in span(basis.values()): continue
                    opts = quartics(z,tor,A,B,ps)
                    for opt in opts[:4]:
                        nquartic += 1
                        P = search_quartic(opt,A,B,ps)
                        if P is not None:
                            u,y,v = P
                            assert put(basis,key(u,v,A,B,ps))
                            added.append(P)
                            break
            if added: extra[d,i,K] = added
            r = len(raw)+len(added)
            after[U,r] += 1
            if r<U: unresolved[d,i,K] = (U,r)
assert sorted(before.values())==sorted((468,18,484,30,44,1))
print("Directional bound:",H,"quartic parametrizations tested:",nquartic)
print("Before:",sorted(before.items()))
print("After (Selmer upper bound, independent points):",sorted(after.items()))
print("Append these exact seeds (u,y,v), meaning (u/v^2,y/v^3):",extra)
print("Still deficient relative to 2-Selmer:",unresolved)
```
