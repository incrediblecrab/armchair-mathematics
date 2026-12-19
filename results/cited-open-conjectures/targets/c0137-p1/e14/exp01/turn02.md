```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
          "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"

from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from math import isqrt, prod
import numpy as np
from sympy import Poly, ZZ, divisors, symbols

# Rebuild the previous finite sieve; its maximum surviving totient was 336.
N = 6 * 336
phi = list(range(N+1))
ps = [[] for _ in phi]
for p in range(2, N+1):
    if not ps[p]:
        for j in range(p, N+1, p):
            ps[j].append(p)
            phi[j] -= phi[j]//p

def series(t, d, sign=1):
    terms = [(t, sign)]
    for p in ps[t]:
        terms += [(k//p, -s) for k,s in terms]
    a = [1] + [0]*d
    for k,s in terms:
        if s == 1:
            for j in range(d, k-1, -1):
                a[j] -= a[j-k]
        else:
            for j in range(k, d+1):
                a[j] += a[j-k]
    return tuple(a)

@cache
def cy(t):
    return (-1,1) if t == 1 else series(t, phi[t])

@cache
def oddnorm(t):
    return sum(map(abs, series(t, t-phi[t], -1)))

I = [t for t in range(2,N+1) if phi[t] <= 336]
H = {}
for t in I:
    r = prod(p for p in ps[t] if p != 2)
    H[t] = oddnorm(r) if r > 1 else (2 if t == 2 else 1)

def allowed(t,c):
    h = 1 << (len(ps[t])-1)
    return ((1 << max(0,phi[t]-174*h)) <= c**20 and
            (1 << max(0,phi[t]-134)) <= (c*H[t])**20)

ordinary = [t for t in I if allowed(t,1)]
pairs = {(t,u) for t in ordinary for u in ordinary
         if phi[t] > 8 and phi[t] > phi[u]}
for t in I:
    if phi[t] <= 8:
        continue
    for p in ps[t]:
        u = t
        while u % p == 0:
            u //= p
            if u > 1 and phi[u] < phi[t] and allowed(t,p) and allowed(u,p):
                pairs.add((t,u))
assert len(pairs) == 63491
active = sorted({t for pair in pairs for t in pair})
ix = {t:i for i,t in enumerate(active)}
ij = np.array([(ix[t],ix[u]) for t,u in sorted(pairs)], dtype=np.int32)
C = np.zeros((len(active),337), dtype=np.float64)
for j,t in enumerate(active):
    C[j,:phi[t]+1] = cy(t)

def localsieve(p,ij):
    radix = p**np.arange(8,dtype=np.int64)
    digits = np.arange(p**8)[:,None]//radix % p
    neg = ((-digits % p) @ radix).astype(np.uint16)
    mods = digits[digits[:,0] == 1]
    left,right = ij.T
    keep = np.zeros(len(ij), dtype=bool)
    assert (p-1)*np.abs(C).sum(axis=1).max() < 2**52
    for j in range(0,len(mods),32):
        m = mods[j:j+32]
        k = len(m)
        P = np.zeros((337,k,8),dtype=np.int16)
        P[0,:,0] = 1
        for d in range(336):
            a = -P[d,:,7:8]*m
            a[:,1:] += P[d,:,:-1]
            P[d+1] = a % p
        w = (C @ P.reshape(337,8*k).astype(np.float64)).astype(np.int64)
        r = ((w.reshape(len(active),k,8) % p) @ radix).astype(np.uint16)
        s = neg[r]
        for j0 in range(0,len(ij),8192):
            sl = slice(j0,j0+8192)
            keep[sl] |= (r[left[sl]] == s[right[sl]]).any(axis=1)
    return ij[keep]

for p in (2,3):
    ij = localsieve(p,ij)
surv = [(active[i],active[j]) for i,j in ij]
digest = sha256("".join(f"{t},{u}\n" for t,u in surv).encode()).hexdigest()
assert digest == "9f1c2c40553f47e8d1d85777f881704f4cd02fad27204b4f71e5e6a75c45a4ce"
print("Reproduced",len(surv),"survivors:",digest,flush=True)

def ev(A,z):
    x = 0
    for a in reversed(A):
        x = z*x+a
    return x

@cache
def divs(n):
    assert n > 0
    return tuple(map(int,divisors(n)))

@cache
def lowterms(F):
    return tuple((j,a) for j,a in enumerate(F[:-1]) if a)

def quotient(A,F):
    # Exact long division of monic integer polynomials; None means nonzero remainder.
    if len(A) < len(F):
        return None
    r = list(A)
    d = len(F)-1
    Q = [0]*(len(A)-d)
    terms = lowterms(F)
    for k in range(len(Q)-1,-1,-1):
        a = Q[k] = r[k+d]
        if a:
            for j,b in terms:
                r[k+j] -= a*b
    return None if any(r[:d]) else tuple(Q)

@cache
def cy2(k):
    return ev(cy(k),2)

def strip(A,gap):
    # Lemma 3.1 restricts the orders, not just the degrees.
    y = ev(A,2)
    removed = []
    for k in divs(gap):
        if k == 1 and sum(A) != 0:
            continue
        v = cy2(k)
        while y % v == 0:
            Q = quotient(A,cy(k))
            if Q is None:
                break
            A,y = Q,y//v
            removed.append(k)
    return A,tuple(removed)

# Exact octic reconstruction, not a heuristic modular-factor test.
# Use F(1), F(-1), F(i), F(w), F(-w), where w^2+w+1=0.
# Each value must divide the corresponding value of the stripped sum.
# Z[i] and Z[w] have finite unit groups; enumerate ALL element divisors.
@cache
def representations(n, eisen):
    out = set()
    if eisen:
        B = isqrt(4*n//3)
        for b in range(-B,B+1):
            v = 4*n-3*b*b
            j = isqrt(v)
            if j*j == v and (b+j)%2 == 0:
                out.update((((b+j)//2,b),((b-j)//2,b)))
    else:
        B = isqrt(n)
        for b in range(-B,B+1):
            j = isqrt(n-b*b)
            if j*j+b*b == n:
                out.update(((j,b),(-j,b)))
    return tuple(sorted(out))

@cache
def ring_divisors(s,t,eisen):
    n = s*s+t*t-(s*t if eisen else 0)
    assert n > 0, ("unstripped root of unity",s,t)
    out = []
    for d in divs(n):
        for a,b in representations(d,eisen):
            if ((s*a+t*b-(s*b if eisen else 0)) % d == 0
                    and (t*a-s*b) % d == 0):
                out.append((a,b))
    return tuple(out)

def probes(A):
    r = [sum(A[k::6]) for k in range(6)]
    z = [r[0]+r[3], r[1]+r[4], r[2]+r[5]]
    y = [r[0]-r[3], r[4]-r[1], r[2]-r[5]]
    return (sum(r), sum(r[::2])-sum(r[1::2]),
            (sum(A[::4])-sum(A[2::4]),sum(A[1::4])-sum(A[3::4])),
            (z[0]-z[2],z[1]-z[2]), (y[0]-y[2],y[1]-y[2]))

def candidates(A):
    vp,vm,gi,zw,yw = probes(A)
    assert vp > 0 and vm > 0
    gs = ring_divisors(*gi,False)
    zs = ring_divisors(*zw,True)
    ys = defaultdict(list)
    for l,m in ring_divisors(*yw,True):
        ys[l-2*m].append((l,m))
    for sp in divs(vp):
        for sm in divs(vm):
            if (sp-sm)%2:
                continue
            E = (sp+sm)//2-2       # b+d+f
            O = (sp-sm)//2          # a+c+e+g
            for u,v in gs:
                if (E+u)%2 or (O+v)%2:
                    continue
                d = (u+E-2)//2
                P = (O+v)//2        # a+e
                Q = O-P             # c+g
                for j,k in zs:
                    for l,m in ys.get(2*(E-3*d+2)-j+2*k,()):
                        if (j-l)%2 or (k-m)%2:
                            continue
                        b = d-1-(k+m)//2
                        f = E-d-b
                        odd0,odd1 = (j-l)//2,(k-m)//2
                        num = odd1-Q+2*P+odd0
                        if num%3:
                            continue
                        a = num//3
                        c = P+odd0-a
                        F = (1,a,b,c,d,P-a,f,Q-c,1)
                        yield F

def mul(A,B):
    C = [0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            C[i+j] += a*b
    return tuple(C)

# A height-four irreducible octic control (its mod-2 reduction is the AES octic),
# including a deliberately repeated cyclotomic factor to exercise exact stripping.
control = (1,1,0,1,1,0,4,0,1)
B = mul(control,(2,0,1))
A = mul(B,mul(mul(cy(3),cy(3)),cy(4)))
assert strip(A,12) == (B,(3,3,4))
assert control in set(candidates(B))
assert quotient(B,control) == (2,0,1)
print("Positive control: recovered height-four octic and stripped orders 3,3,4.",flush=True)

x = symbols("x")
count = Counter()
pairs_at = Counter()
orders = Counter()
example = {}
for seq,(t,u) in enumerate(surv,1):
    S = list(cy(t))
    for j,a in enumerate(cy(u)):
        S[j] += a
    S = tuple(S)
    A,removed = strip(S,phi[t]-phi[u])
    orders.update(removed)
    count["pairs with cyclotomics"] += bool(removed)
    if len(A) <= 9:
        continue
    stage = set()
    values = tuple(ev(A,z) for z in (2,-2,3,-3))
    assert all(values)
    for F in candidates(A):
        count["interpolated"] += 1
        if F == F[::-1]:
            continue
        stage.add("nonreciprocal")
        count["nonreciprocal"] += 1
        for z,y in zip((2,-2,3,-3),values):
            v = ev(F,z)
            if not v or y%v:
                break
            key = "through "+str(z)
            count[key] += 1
            stage.add(key)
            example[key] = (t,u,F)
        else:
            if quotient(A,F) is not None:
                count["exact octic divisors"] += 1
                stage.add("exact octic divisors")
                s = Poly.from_list(list(reversed(S)),x,domain=ZZ)
                ff = Poly.from_list(list(reversed(F)),x,domain=ZZ)
                print("EXACT DIVISOR",t,u,"removed",removed,"ascending",F,
                      "irreducible",ff.is_irreducible,
                      "factor_list",s.factor_list(),flush=True)
    pairs_at.update(stage)
    if seq%3000 == 0:
        print("Processed",seq,"pairs;",dict(count),flush=True)

print("FINAL candidate counts:",dict(count))
print("FINAL distinct pairs by stage:",dict(pairs_at))
print("Removed cyclotomics, total and order histogram:",sum(orders.values()),sorted(orders.items()))
print("Last examples by evaluation stage (ascending coefficients):",example)
```
