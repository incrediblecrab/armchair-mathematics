```python
from itertools import accumulate
from math import comb
from fractions import Fraction
from collections import Counter

def span_extend(U, v):
    V = U
    while U:
        b = U & -U
        U -= b
        V |= 1 << ((b.bit_length()-1) ^ v)
    return V

def ambient(r):
    spans = {1: 0}
    for v in range(1, 1 << r):
        for U, d in list(spans.items()):
            if not (U >> v) & 1:
                spans[span_extend(U,v)] = d+1
    return sorted(spans.items(), key=lambda p:p[1])

def lattice(amb, E):
    ranks = {}
    for U,d in amb:
        ranks.setdefault(U & E,d)
    flats = list(ranks)
    rk = list(ranks.values())
    below = [[i for i in range(j) if flats[i] & ~F == 0] for j,F in enumerate(flats)]
    return flats,rk,below

def transform(a, sign):
    a = a[:]
    for k in range((len(a)-1).bit_length()):
        b = 1 << k
        for i in range(len(a)):
            if i & b:
                a[i] += sign*a[i^b]
    return a

def flags(rk,below):
    F = [[1]]
    for j in range(1,len(rk)):
        f = [0]*(1 << (rk[j]-1))
        f[0] = 1
        for i in below[j][1:]:
            b = 1 << (rk[i]-1)
            for k,n in enumerate(F[i]):
                f[b+k] += n
        F.append(f)
    f = F[-1]
    h = transform(f,-1)
    return f,transform(h[::-1],1)

def gaps(mask,r):
    ends = [0]+[i for i in range(1,r) if mask >> (i-1) & 1]+[r]
    return [b-a for a,b in zip(ends,ends[1:])]

def transfer(W,r):
    CW = []
    for I in range(1 << r):
        d = gaps(I,r+1)
        p = [0]*(r+1)
        for j,end in enumerate(accumulate(d)):
            e = d[:]
            e[j] -= 1
            e = [x for x in e if x]
            K = sum(1 << (a-1) for a in list(accumulate(e))[:-1])
            p[end-1] += W[K]
        CW.append(p)
    return CW

def cone_gamma(CW,r):
    G = [[0]*(r+1) for _ in range(r//2+1)]
    for T in range(1 << (r-1)):
        if T & (T<<1): continue
        I = T
        while True:
            s = (-1)**((T^I).bit_count())
            p = G[T.bit_count()]
            for j,n in enumerate(CW[I]): p[j] += s*n
            if I == 0: break
            I = (I-1)&T
    return G

def ev(p,q):
    y = 0
    for a in reversed(p): y = y*q+a
    return y

def lifted(g,r):
    H = [0]*(r+1)
    for i,c in enumerate(g):
        for j in range(r-2*i+1):
            H[j+i] += c*comb(r-2*i,j)
    return H

def direct(rk,below):
    N = len(rk)
    mu = [[0]*N for _ in rk]
    H = [[1]]
    for j in range(N):
        mu[j][j] = 1
        if not j: continue
        h = [0]*rk[j]
        for i in below[j]:
            d = rk[j]-rk[i]
            z = [0]*(d+1)
            for w in below[j]:
                if mu[i][w]:
                    z[rk[w]-rk[i]] += mu[i][w]
            mu[i][j] = -sum(z)
            z[d] = mu[i][j]
            assert sum(z)==0
            for k,n in enumerate(accumulate(z[:-1])):
                a = -((-1)**d)*n
                for l,c in enumerate(H[i]): h[k+l] += a*c
        H.append(h)
    weighted = [[1]]
    for j in range(1,N):
        w = [0]*(1 << (rk[j]-1))
        w[0] = abs(mu[0][j])
        for i in below[j][1:]:
            b = 1 << (rk[i]-1)
            for k,n in enumerate(weighted[i]):
                w[b+k] += n*abs(mu[i][j])
        weighted.append(w)
    return H[-1],weighted[-1]

def disc(G):
    a,b,c = G
    p = [0]*(2*len(a)-1)
    for i in range(len(a)):
        for j in range(len(a)):
            p[i+j] += b[i]*b[j]-4*a[i]*c[j]
    return p

def shift(p,s):
    return [sum(c*comb(i,j)*s**(i-j) for i,c in enumerate(p) if i>=j)
            for j in range(len(p))]

A4 = ambient(4)
base = [1,2,3,4,8,13]
E = sum(1<<v for v in base)
_,rk,below = lattice(A4,E)
f,W = flags(rk,below)
CW = transfer(W,4)
EG = sum(1<<v for v in [16]+base+[16+v for v in base])
fl,rk,below = lattice(ambient(5),EG)
H,actualW = direct(rk,below)
G = cone_gamma(CW,4)
assert actualW == [ev(p,2) for p in CW]
assert H == lifted([ev(p,2) for p in G],4)
print("inversion check: binary base",base,"cone flats by rank",sorted(Counter(rk).items()),
      "all",len(CW),"weighted flags agree; gamma",[ev(p,2) for p in G],"H*",H)

axes = (1,2,4,8)
optional = [v for v in range(1,16) if v not in axes]
axis_mask = sum(1<<v for v in axes)
count = 0
distinct = set()
best = {}
mins = None
no_cert = []
for S in range(1<<len(optional)):
    E = axis_mask | sum(1<<v for j,v in enumerate(optional) if S>>j&1)
    L,rk,below = lattice(A4,E)
    if not any(F.bit_count()>d for F,d in zip(L,rk) if d<4):
        continue
    f,W = flags(rk,below)
    count += 1
    if tuple(W) in distinct: continue
    distinct.add(tuple(W))
    G = cone_gamma(transfer(W,4),4)
    lim = [p[-1] for p in G]
    assert lim == [W[0],sum(W[1<<i]-W[0] for i in range(3)),f[2]-1]
    disk = shift(disc(G),2)
    if min(disk)<0 or not disk[0]: no_cert.append((E,disk))
    mins = disk if mins is None else list(map(min,mins,disk))
    for q in (2,4,8,16,256,'limit'):
        m,a,b = lim if q=='limit' else [ev(p,q) for p in G]
        score = Fraction(4*m*b,a*a)
        if q not in best or score>best[q][0]:
            best[q] = (score,[v for v in range(1,16) if E>>v&1],(m,a,b))
print("all nonuniform binary rank-4 bases up to choice of basis:",count,
      "labeled restrictions,",len(distinct),"distinct weighted flag vectors")
print("coefficientwise minima of discriminant in (q-2), ascending:",mins)
print("uncertified by shifted coefficients:",len(no_cert),no_cert[:1])
for q,data in best.items(): print("max 4mB/A^2",q,*data)
```
