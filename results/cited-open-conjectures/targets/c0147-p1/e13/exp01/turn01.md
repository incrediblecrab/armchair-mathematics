```python
from collections import Counter
from functools import cache
from itertools import permutations, accumulate
from math import factorial, prod
from hashlib import sha256
import numpy as np
from sympy import prevprime

mu = (14, 11, 5)
R = (10, 10, 10)
A, B, n = 156, 51, 30
G = sorted((30-b-c, b, c) for c in range(6) for b in range(c, 31)
           if 30-b-c >= max(14, b))
assert G[0] == mu

# Cauchy projection: F = c'_mu [P_mu(Y)] s_lambda[(1-t)Y/(1-q)],
# where Y has three variables. Only monomials indexed by G can contribute.
# Compute [P_mu]m_g by triangular inversion of the horizontal-strip formula.
@cache
def cells(g):
    return tuple((i, j, g[i]-1-j, sum(x > j for x in g[i+1:]))
                 for i in range(3) for j in range(g[i]))

signatures = []
sig_ids = {}
@cache
def strip(old, new):
    e = Counter()
    for i, j, a, l in cells(old):
        if new[i] == old[i] or sum(x > j for x in new[i+1:]) != l:
            continue
        b = new[i]-1-j
        e[a, l+1] += 1
        e[b+1, l] += 1
        e[a+1, l] -= 1
        e[b, l+1] -= 1
    sig = tuple(sorted((a, b, v) for (a, b), v in e.items() if v))
    if sig not in sig_ids:
        sig_ids[sig] = len(signatures)
        signatures.append(sig)
    return sig_ids[sig]

projection = []
for ig, g in enumerate(G):
    row = []
    for ir, r in enumerate(G[:ig]):
        if r[0] > g[0] or r[2] < g[2]:
            continue
        chains = []
        for y in range(g[2], g[1]+1):
            x = r[0]+r[1]-y
            if g[0] >= x >= g[1] and x >= r[0] >= y:
                mid = (x, y, 0)
                chains.append((strip((r[0], 0, 0), mid), strip(mid, g)))
        if chains:
            row.append((ir, chains))
    projection.append(row)

# For C=(1-t)/(1-q), expand s_(3^10)[CY] by the dual Cauchy identity.
# The coefficient of y^g is sum c_{beta,eta}^{alpha^c}
# s_{alpha'}[C] s_{beta'}[C] s_{eta'}[C], |alpha|,|beta|,|eta|=g.
shapes = [(x,y,z) for x in range(11) for y in range(x+1) for z in range(y+1)]
ids = {s:i for i,s in enumerate(shapes)}
by_size = [[s for s in shapes if sum(s) == i] for i in range(31)]
perms = [(p, (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1,3)))
         for p in permutations(range(3))]
def kostka3(s, r):
    if min(r) < 0:
        return 0
    z = r[0]+r[1]
    return max(0, min(s[0], z-s[2])-max(s[1], z-s[1], r[0], r[1])+1)

products = []
for g in G:
    terms = Counter()
    for alpha in by_size[g[0]]:
        target = tuple(10-x for x in alpha[::-1])
        for beta in by_size[g[1]]:
            if any(x > y for x,y in zip(beta,target)):
                continue
            b = tuple(beta[i]+2-i for i in range(3))
            weights = [(tuple(target[i]+2-i-b[p[i]] for i in range(3)),sgn)
                       for p,sgn in perms]
            for eta in by_size[g[2]]:
                lr = sum(sgn*kostka3(eta,r) for r,sgn in weights)
                assert lr >= 0
                if lr:
                    terms[tuple(sorted((ids[alpha],ids[beta],ids[eta])))] += lr
    products.append(list(terms.items()))

needed = sorted({(a,b) for sig in signatures for a,b,v in sig})
qnodes = list(range(2, 2+A+1))
tnodes = list(range(2, 2+B+1))
class Singular(Exception):
    pass

def invfield(x, p):
    if np.any(x == 0):
        raise Singular
    r, e = 1, p-2
    while e:
        if e & 1:
            r = r*x % p
        x = x*x % p
        e //= 2
    return r

def grid(qs, p):
    q = np.array(qs, dtype=np.int64)[:,None]
    t = np.array(tnodes, dtype=np.int64)[None,:]
    qp, tp = [np.ones_like(q)], [np.ones_like(t)]
    for _ in range(30):
        qp.append(qp[-1]*q % p)
    for _ in range(3):
        tp.append(tp[-1]*t % p)
    f = {(a,b):(1-qp[a]*tp[b]) % p for a,b in needed}
    fi = {ab:invfield(v,p) for ab,v in f.items()}
    psi = []
    for sig in signatures:
        v = 1
        for a,b,e in sig:
            fac = (f if e > 0 else fi)[a,b]
            for _ in range(abs(e)):
                v = v*fac % p
        psi.append(v)
    L = []
    for ig,row in enumerate(projection):
        v = int(ig == 0)
        for ir,chains in row:
            m = sum(psi[a]*psi[b] % p for a,b in chains) % p
            v = (v-L[ir]*m) % p
        L.append(v)

    # Hook-content principal specialization of s_{shape'}[C].
    rownum = []
    for i in range(3):
        seq = [1]
        for j in range(10):
            seq.append(seq[-1]*((qp[j]-t*qp[i]) % p) % p)
        rownum.append(seq)
    ih = {h:invfield((1-qp[h]) % p,p) for h in range(1,13)}
    S = []
    for s in shapes:
        v = 1
        for i in range(3):
            v = v*rownum[i][s[i]] % p
        deninv = 1
        for _,_,a,l in cells(s):
            deninv = deninv*ih[a+l+1] % p
        S.append(v*deninv % p)
    ans = 0
    for lm,terms in zip(L,products):
        coeff = 0
        for (i,j,h),mult in terms:
            coeff = coeff + mult*((S[i]*S[j] % p)*S[h] % p)
        ans = (ans+lm*(coeff % p)) % p
    for _,_,a,l in cells(mu):
        ans = ans*((1-qp[a+1]*tp[l]) % p) % p
    return ans

def lagrange(nodes,p):
    poly = [1]
    for x in nodes:
        poly = [((poly[i-1] if i else 0)-(x*poly[i] if i<len(poly) else 0)) % p
                for i in range(len(poly)+1)]
    cols = []
    for x in nodes:
        d = prod(x-y for y in nodes if y != x) % p
        b = [1]
        for v in poly[-2:0:-1]:
            b.append((v+x*b[-1]) % p)
        cols.append([v*pow(d,-1,p) % p for v in reversed(b)])
    return np.array(cols,dtype=np.int64).T

def matmod(x,y,p):
    z = np.zeros((x.shape[0],y.shape[1]),dtype=np.int64)
    for i in range(0,x.shape[1],6):
        z = (z+x[:,i:i+6] @ y[i:i+6,:]) % p
    return z

# (2.5) bounds the bidegree by (156,51). Ten-variable alternant
# extraction bounds every absolute coefficient by 10! * 20^30.
bound = factorial(10)*20**30
M, p = 1, 2**30
lifted = [0]*((A+1)*(B+1))
primes = []
while M <= 2*bound:
    p = int(prevprime(p))
    try:
        values = np.vstack([grid(qnodes[i:i+24],p) for i in range(0,len(qnodes),24)])
    except Singular:
        continue
    coeff = matmod(matmod(lagrange(qnodes,p),values,p),lagrange(tnodes,p).T,p)
    inv = pow(M,-1,p)
    lifted = [z+M*((int(v)-z)*inv % p) for z,v in zip(lifted,coeff.flat)]
    M *= p
    primes.append(p)
lifted = [v if 2*v<M else v-M for v in lifted]
assert max(map(abs,lifted)) <= bound
assert lifted == lifted[::-1]
F = [(a,i,lifted[a*(B+1)+i]) for a in range(A+1) for i in range(B+1)
     if lifted[a*(B+1)+i]]
f0 = [lifted[a*(B+1)] for a in range(A+1)]
print("primes",primes,"F terms, max abs",len(F),max(map(abs,lifted)))
print("F(q,0): min, sum, support endpoints",min(f0),sum(f0),
      next(i for i,v in enumerate(f0) if v),max(i for i,v in enumerate(f0) if v))
print("F SHA256 (dense q-major decimal lines)",
      sha256("".join(f"{z}\n" for z in lifted).encode()).hexdigest())

samples = {}
small = Counter()
support = Counter()
zero_k = []
actual_negative = None
for k in range(1,187):
    D = A+B*k-n
    v = [0]*(D+n+1)
    for a,i,z in F:
        v[a+i*k] += z
    for _ in range(n):
        v = list(accumulate(v))
    assert not any(v[D+1:]), ("nonzero remainder",k)
    v = v[:D+1]
    assert v == v[::-1]
    if k <= 156:
        if not any(v):
            zero_k.append(k)
        else:
            lo = next(i for i,x in enumerate(v) if x)
            support[lo,v[lo],all(x>0 for x in v[lo:D-lo+1])] += 1
            if k <= 7:
                print("small k, endpoints and endpoint coefficient",k,lo,D-lo,v[lo])
        for x in v[:D//2+1]:
            small[(x>0)-(x<0)] += 1
    else:
        samples[k] = v
    if actual_negative is None and min(v)<0:
        d = next(d for d,x in enumerate(v) if x<0)
        actual_negative = (k,d,v[d])
print("zero k",zero_k,"small midpoint sign counts",dict(small),
      "support (lo,endpoint coeff,gapless): counts",dict(support))
print("actual negative at k<=186:",actual_negative)

def diffs(v):
    while v:
        yield v[0]
        v = [b-a for a,b in zip(v,v[1:])]

digest = sha256()
stats = [Counter(),Counter()]
mins = [None,None]
first_bad = [None,None]
def record(kind, coord, z):
    stats[kind][(z>0)-(z<0)] += 1
    if mins[kind] is None or z < mins[kind]:
        mins[kind] = z
    if first_bad[kind] is None and z<0:
        first_bad[kind] = (coord,z)
    digest.update(f"{z}\n".encode())

for j in range(1,26):
    for h in range(156):
        for r,z in enumerate(diffs([samples[k][j*k+h] for k in range(157,187)])):
            record(0,(j,h,r),z)
for j in range(1,26):
    dw = [list(diffs([samples[157+u+w][j*(157+u+w)+156+u] for w in range(30-u)]))
          for u in range(30)]
    for s in range(30):
        for r,z in enumerate(diffs([dw[u][s] for u in range(30-s)])):
            record(1,(j,r,s),z)
print("Newton sign counts, minima, first negative",
      [dict(c) for c in stats],mins,first_bad)
print("Newton SHA256 (j,h,r then j,s,r; decimal lines)",digest.hexdigest())
print("all-k certificate passed:",
      min(f0)>=0 and small[-1]==0 and all(c[-1]==0 for c in stats))
```
