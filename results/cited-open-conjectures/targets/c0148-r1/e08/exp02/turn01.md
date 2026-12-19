```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import factorial, prod
from sympy import Matrix, ZZ
from sympy.polys.rings import ring

R, q = ring("q", ZZ)
one, zero = R.one, R.zero

def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for tail in partitions(n-k, k):
            yield (k,) + tail

def cells(lam):
    return [(i, j) for i, row in enumerate(lam, 1) for j in range(1, row+1)]

def leg(lam, i, j):
    return sum(row >= j for row in lam[i:])

def B(lam):
    return sum(i*row for i, row in enumerate(lam, 1))

def D(lam):
    return sum(row*(row-1)//2 for row in lam)

@cache
def qi(h):
    assert h > 0
    return sum((q**i for i in range(h)), zero)

def full(lam, m, N):
    return q**(m*(B(lam)-sum(lam))+D(lam)) * prod(
        (qi(m*(N+1-i)-j+1) for i,j in cells(lam)), start=one)

def schur_ps(lam, m, N):
    num = den = one
    for i,j in cells(lam):
        num *= q**(m*(N+j-i))-1
        den *= q**(m*(lam[i-1]-j+leg(lam,i,j)+1))-1
    return q**(m*(B(lam)-sum(lam))) * num.exquo(den)

base = (3,2,1)
parts = list(partitions(6,6))
idx = {p:i for i,p in enumerate(parts)}
small = [p for p in parts if len(p) <= 4]

# Monomial coefficients of H-tilde_321 by (2.3), keeping inv and maj separate.
reading = sorted(cells(base), key=lambda c: (-c[0], c[1]))
pos = {c:k for k,c in enumerate(reading)}
desc = [(pos[i,j],pos[i-1,j],1+leg(base,i,j)) for i,j in reading if i>1]
triples = [(pos[i,j],pos[i,k],pos.get((i-1,j),6))
           for i,j in reading for k in range(j+1,base[i-1]+1)]
H = []
for nu in parts:
    letters = tuple(v for v,count in enumerate(nu) for _ in range(count))
    row = Counter()
    for word in set(permutations(letters)):
        w = word + (99,)  # below the bottom row
        maj = sum(h for a,b,h in desc if w[a]>w[b])
        inv = sum(((w[a]>w[b])+(w[a]>w[c])+(w[b]>w[c])) % 2
                  for a,b,c in triples)
        row[inv,maj] += 1
    H.append(row)

# M[nu,rho] = [m_nu]p_rho: distribute the labeled power-sum factors.
@cache
def assign(rho, left):
    if not rho:
        return int(not any(left))
    k = rho[0]
    return sum(assign(rho[1:],left[:i]+(v-k,)+left[i+1:])
               for i,v in enumerate(left) if v>=k)

M = Matrix([[assign(rho,nu) for rho in parts] for nu in parts])
scale = factorial(6)
I = scale*M.inv()
assert all(x.is_Integer for x in I)

# Extract [s_lam]p_rho with the four-variable Vandermonde alternant.
char = {}
for lam in small:
    padded = lam+(0,)*(4-len(lam))
    v = [0]*len(parts)
    for p in permutations(range(4)):
        exps = [padded[i]+p[i]-i for i in range(4)]
        if min(exps)<0:
            continue
        nu = tuple(sorted(filter(None,exps),reverse=True))
        sign = (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        for a in range(len(parts)):
            v[a] += sign*int(M[idx[nu],a])
    char[lam] = v

@cache
def base_schur(m):
    mono = [sum((int(c)*q**(a+m*b) for (a,b),c in h.items()),zero) for h in H]
    weighted = []
    for a,rho in enumerate(parts):
        h = sum((int(I[a,b])*f for b,f in enumerate(mono)),zero)
        weighted.append(h*prod((q**(m*k)-1 for k in rho),start=one))
    # (1.4): F_m = H-tilde[(q^m-1)X;q,q^m]/(q-1)^6.
    ret = {}
    for lam,v in char.items():
        f = sum((z*g for z,g in zip(v,weighted)),zero).exquo(scale*(q-1)**6)
        if f:
            ret[lam] = f
    assert ret[base] == prod(
        (q**(base[i-1]-j)*qi(m*(leg(base,i,j)+1)-(base[i-1]-j))
         for i,j in cells(base)), start=one)
    return ret

for r in (3,4,5):
    mu = tuple(r+s for s in (3,2,1,0))
    n = sum(mu)
    for m in (r,r+1):
        # The rightmost staircase contributes the integral factor already in
        # F_321. Each of the remaining 4r cells contributes this shifted factor.
        extra = prod((q**(mu[i-1]-j)*qi(m*(5-i)-(mu[i-1]-j))
                      for i,j in cells(mu) if j<=r),start=one)
        C = {tuple(r+x for x in lam+(0,)*(4-len(lam))):extra*f
             for lam,f in base_schur(m).items()}
        assert sum((f*schur_ps(lam,m,4) for lam,f in C.items()),zero) == full(mu,m,4)
        total = full(mu,m,5)
        known = sum((f*schur_ps(lam,m,5) for lam,f in C.items()),zero)
        res = total-known
        W = B(mu)*m+D(mu)-n+4*m*n
        assert all(res.get((W-d,),0)==c for (d,),c in res.items())
        ds = sorted(d for (d,),c in res.items() if c)
        neg = [d for d in ds if res[d,]<0]
        print("r,m",r,m,"known shapes",len(C),"support bounds", (ds[0],ds[-1]) if ds else None,
              "positive",len(ds)-len(neg),"negative",len(neg),
              "edge",int(res[ds[0],]) if ds else None,"R(1)",int(sum(res.values())),flush=True)
        if neg:
            d = neg[0]
            print("WITNESS mu,k,d",mu,-m,d,"full,known,residual",
                  *(int(f.get((d,),0)) for f in (total,known,res)),flush=True)
```
