```python
from itertools import combinations, product
from math import comb
from functools import lru_cache
import numpy as np
import time

P = 65537
rho = (0, 0, 1, 4, 9, 15)
delta = tuple(int(r == 0) for r in rho)
T = 17
qs = (0, 1, 7)
start = time.monotonic()

@lru_cache(None)
def mons(d):
    return tuple((i, j, d-i-j) for i in range(d+1) for j in range(d-i+1)) if d >= 0 else ()

def rankp(A):
    A = A.copy()
    r = 0
    for j in range(A.shape[1]):
        nz = np.flatnonzero(A[r:, j])
        if not len(nz):
            continue
        i = r + int(nz[0])
        if i != r:
            A[[r, i]] = A[[i, r]]
        nz = r + nz[1:]
        if len(nz):
            factors = A[nz, j] * pow(int(A[r, j]), -1, P) % P
            A[nz, j:] = (A[nz, j:] - factors[:, None]*A[r, j:]) % P
        r += 1
        if r == A.shape[0]:
            break
    return r

branches = []
for S in combinations(range(6), 3):
    I = tuple(i for i in range(6) if i not in S)
    roots = tuple(((-1,) if not delta[j] else ()) + tuple(i for i in I if i < j) for j in S)
    for b in product(*(range(len(L)) for L in roots)):
        image = {i: i for i in I}
        prior = []
        for j,L,a in zip(S,roots,b):
            image[j] = L[a]
            prior.extend((L[a], h) for h in L[:a])
        shift = sum(delta[j] for j in S) + sum(b)
        branches.append((S,I,image,prior,shift))

print("branch counts by Newton shift:", {d:sum(B[-1]==d for B in branches) for d in sorted({B[-1] for B in branches})}, flush=True)

@lru_cache(None)
def placement(d,k,v):
    out = {m:i for i,m in enumerate(mons(d))}
    return np.array([out[tuple(a+b for a,b in zip(m,v))] for m in mons(d-k)], dtype=np.intp)

def pure_pair(B, k):
    S,I,image,prior,_ = B
    F,G = {},{}
    unit = {i:tuple(int(j==i) for j in I) for i in I}
    for j in range(6):
        h = image[j]
        if h == -1:
            continue
        v = tuple(k*x for x in unit[h])
        F[v] = F.get(v,0) + 1
        G[v] = G.get(v,0) + rho[j] + 17*(delta[j] if j in S else k)
    for a,h in prior:
        for i in range(k+1):
            if (a == -1 and k-i) or (h == -1 and i):
                continue
            v = tuple((k-i)*int(j==a) + i*int(j==h) for j in I)
            G[v] = G.get(v,0) + 17
    return F,G

M = [0]*(T+1)
Mtr = [0]*(T+1)
H = [0]*(T+1)
screen = np.zeros((len(qs),T+1),dtype=np.int64)
bad = []
for ib,B in enumerate(branches):
    S,I,image,prior,shift = B
    potentials = {k:pure_pair(B,k) for k in (1,2,3)}
    for t in range(shift,T+1):
        d = t-shift
        n = len(mons(d))
        M[t] += n
        Mtr[t] += -n if 1 in S else d//2+1
        h0 = (1,2,2,1)[d] if d<=3 else 0
        H[t] += h0
        widths = [len(mons(d-k)) for k in (1,2,3)]
        C = np.zeros((n,sum(widths)),dtype=np.int64)
        L = np.zeros_like(C)
        offset = 0
        for k,w in zip((1,2,3),widths):
            if not w:
                continue
            cols = np.arange(offset,offset+w)
            F,G = potentials[k]
            for v,c in F.items():
                C[placement(d,k,v),cols] += c
            for v,c in G.items():
                L[placement(d,k,v),cols] += c
            E = np.array(mons(d-k))
            for a in range(3):
                v = tuple(k*int(i==a) for i in range(3))
                L[placement(d,k,v),cols] += 17*E[:,a]
            offset += w
        for iq,q in enumerate(qs):
            r = rankp((C+q*L)%P)
            screen[iq,t] += r
            if r != n-h0:
                bad.append((ib,S,tuple(image[j] for j in S),t,q,r,n-h0))
    if (ib+1)%75 == 0:
        print("branches finished",ib+1,"seconds",round(time.monotonic()-start,1),flush=True)

def at(a,d):
    return a[d] if 0 <= d < len(a) else 0

def koszul(a,t):
    return sum((-1)**len(J)*at(a,t-sum(J)) for i in range(4) for J in combinations((1,2,3),i))

print("branch rank exceptions",len(bad),bad[:30])
print("t   M(+,-)   classical H(+,-)   diagonal-block rank sums for q=0,1,7")
for t in range(T+1):
    assert koszul(M,t)==H[t]
    tr = koszul(Mtr,t)
    print(t,((M[t]+Mtr[t])//2,(M[t]-Mtr[t])//2),((H[t]+tr)//2,(H[t]-tr)//2),tuple(map(int,screen[:,t])))
print("seconds",round(time.monotonic()-start,1))
```
