```python
from collections import Counter
from functools import cache
from itertools import accumulate, permutations, count
from math import factorial
from hashlib import sha256
import numpy as np
from sympy import nextprime

mu = (11, 9, 4)
n, A, B = 24, 97, 41
shapes = sorted(((x, y, n-x-y) for x in range(11, n+1)
                 for y in range(x+1) if 0 <= n-x-y <= min(4, y)), reverse=True)
assert shapes[-1] == mu

# Cauchy gives F = c'_mu [P_mu(Y)] s_(3^8)[Y(1-t)/(1-q)], with three Y variables.
# Compute monomial coefficients of the plethysm by dual Jacobi-Trudi.
det = Counter()
for p in permutations(range(3)):
    sign = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
    det[tuple(sorted(8-i+p[i] for i in range(3)))] += sign
splits = {r: [(a, b, r-a-b) for a in range(r+1) for b in range(r-a+1)]
          for r in range(6, 11)}
rhs = []
for x, y, z in shapes:
    C = Counter()
    for (r, s, l), sign in det.items():
        for a, b, c in splits[r]:
            for d, e, f in splits[s]:
                g, h, i = x-a-d, y-b-e, z-c-f
                if min(g, h, i) >= 0:
                    key = tuple(sorted(v for v in (a,b,c,d,e,f,g,h,i) if v))
                    C[key] += sign
    rhs.append({key: v for key, v in C.items() if v})

# Horizontal-strip branching, second paper (22)-(24).
@cache
def strip(big, small):
    C = Counter()
    for row, m in enumerate(small):
        if big[row] == m:
            continue
        for col in range(1, m+1):
            height = sum(v >= col for v in small)
            if height != sum(v >= col for v in big):
                continue
            leg = height-row-1
            a, b = m-col, big[row]-col
            C[a, leg+1] += 1
            C[b+1, leg] += 1
            C[a+1, leg] -= 1
            C[b, leg+1] -= 1
    return tuple(sorted((a,b,e) for (a,b),e in C.items() if e))

edges = [[] for _ in shapes]
for i, big in enumerate(shapes):
    for j in range(i+1, len(shapes)):
        x, y, z = shapes[j]
        if x > big[0] or z < big[2]:
            continue
        paths = []
        for v in range(big[2], big[1]+1):
            u = x+y-v
            if big[0] >= u >= big[1] and u >= x >= v:
                paths.append((strip(big, (u,v)), strip((u,v), (x,))))
        if paths:
            edges[i].append((j, paths))

def lagrange(nodes, p):
    prod = [1]
    for x in nodes:
        new = [0]*(len(prod)+1)
        for i, v in enumerate(prod):
            new[i] = (new[i]-x*v) % p
            new[i+1] = v
        prod = new
    cols = []
    for x in nodes:
        v = 0
        rev = []
        for a in reversed(prod[1:]):
            v = (a+x*v) % p
            rev.append(v)
        denom = 1
        for y in nodes:
            if x != y:
                denom = denom*(x-y) % p
        inv = pow(denom, -1, p)
        cols.append([a*inv % p for a in reversed(rev)])
    return np.array(cols, dtype=np.int64).T

def matmul_mod(X, Y, p):
    Z = np.zeros((X.shape[0], Y.shape[1]), dtype=np.int64)
    for i in range(0, X.shape[1], 8):
        Z = (Z + X[:,i:i+8] @ Y[i:i+8,:]) % p
    return Z

def interpolate(p):
    qs = []
    for x in count(2):
        if all(pow(x,a,p) != 1 for a in range(1,25)):
            qs.append(x)
            if len(qs) == A+1:
                break
    forbidden = {pow(x,-a,p) for x in qs for a in range(25)}
    ts = []
    for y in count(101):
        if all(pow(y,b,p) not in forbidden for b in range(1,4)):
            ts.append(y)
            if len(ts) == B+1:
                break
    q = np.array(qs, dtype=np.int64)[:,None]
    t = np.array(ts, dtype=np.int64)[None,:]
    one = np.ones((A+1,B+1), dtype=np.int64)
    qp, tp = [np.ones_like(q)], [np.ones_like(t)]
    for _ in range(24):
        qp.append(qp[-1]*q % p)
    for _ in range(3):
        tp.append(tp[-1]*t % p)

    @cache
    def factor(a,b,inv):
        v = (1 - qp[a]*tp[b] % p) % p
        if not inv:
            return v
        assert np.all(v)
        e, r = p-2, one
        while e:
            if e & 1:
                r = r*v % p
            v = v*v % p
            e >>= 1
        return r

    @cache
    def psi(key):
        v = one
        for a,b,e in key:
            f = factor(a,b,e<0)
            for _ in range(abs(e)):
                v = v*f % p
        return v

    # E_r = e_r[(1-t)/(1-q)].
    E = [one]
    for r in range(1,11):
        E.append((E[-1]*((qp[r-1]-t) % p) % p)*factor(r,0,True) % p)
    products = {}
    R = []
    for C in rhs:
        v = np.zeros_like(one)
        for key, c in C.items():
            if key not in products:
                w = one
                for r in key:
                    w = w*E[r] % p
                products[key] = w
            v += c*products[key]
        R.append(v % p)

    for i, row in enumerate(edges):
        for j, paths in row:
            v = np.zeros_like(one)
            for key1,key2 in paths:
                v += psi(key1)*psi(key2) % p
            R[j] = (R[j]-R[i]*(v % p)) % p
    F = R[-1]
    for row, m in enumerate(mu):
        for col in range(1,m+1):
            leg = sum(v >= col for v in mu[row+1:])
            F = F*factor(m-col+1,leg,False) % p
    return matmul_mod(matmul_mod(lagrange(qs,p), F, p), lagrange(ts,p).T, p)

# By (2.5) and the eight-variable Schur alternant, |f_ai| <= 8! * 16^24.
bound = factorial(8)*16**24
M = 1
crt = [0]*((A+1)*(B+1))
p = 2**29
while M <= 2*bound:
    p = int(nextprime(p))
    V = interpolate(p).ravel().tolist()
    inv = pow(M,-1,p)
    crt = [x+M*((y-x)*inv % p) for x,y in zip(crt,V)]
    M *= p
crt = [x if 2*x <= M else x-M for x in crt]
assert max(map(abs,crt)) <= bound
terms = [(a,i,crt[a*(B+1)+i]) for a in range(A+1) for i in range(B+1)
         if crt[a*(B+1)+i]]
gnorm = sum(abs(v) for i in range(B+1)
            for v in accumulate(crt[a*(B+1)+i] for a in range(A,0,-1)))
print("F terms, G norm, CRT modulus:", len(terms), gnorm, M)
assert (len(terms),gnorm) == (3158,1156516918540)

def normalized(k):
    D = A+B*k-n
    v = [0]*(D+n+1)
    for a,i,c in terms:
        v[a+k*i] += c
    for _ in range(n):
        v = list(accumulate(v))
    assert not any(v[D+1:]) and v[:D+1] == v[D::-1]
    return v[:D+1]

samples = {k:normalized(k) for k in range(129,153)}
print("sample minima on [25,D-25]:",
      min(min(v[25:-25]) for v in samples.values()))
print("j=0 numerator: lowest degree, leading coefficient, minimum nonzero coefficient:",
      min((a,c) for a,i,c in terms if i == 0), min(c for a,i,c in terms if i == 0))

def differences(v):
    while v:
        yield v[0]
        v = [b-a for a,b in zip(v,v[1:])]

stats = {}
digest = sha256()
def record(kind, key, v):
    s = stats.setdefault(kind, {"neg":0,"zero":0,"pos":0,"min":None,"max":None})
    s["neg" if v < 0 else "pos" if v > 0 else "zero"] += 1
    if s["min"] is None or v < s["min"][0]:
        s["min"] = (v,key)
    if s["max"] is None or v > s["max"][0]:
        s["max"] = (v,key)
    digest.update(f"{kind}:{key}:{v}\n".encode())

for j in range(1,21):
    for h in range(128):
        v = [samples[k][j*k+h] for k in range(129,153)]
        for r,c in enumerate(differences(v)):
            record("fixed",(j,h,r),c)

    # First difference in w for each u, then in u at each fixed w-order.
    W = []
    for u in range(24):
        h = 128+u
        v = [samples[k][j*k+h] for k in range(129+u,153)]
        W.append(list(differences(v)))
    for s in range(24):
        for r,c in enumerate(differences([W[u][s] for u in range(24-s)])):
            record("quadrant",(j,r,s),c)

for kind,s in stats.items():
    print(kind,s)
print("Newton certificate SHA256:", digest.hexdigest())
```
