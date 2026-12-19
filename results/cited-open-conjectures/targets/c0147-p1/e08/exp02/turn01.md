```python
from functools import cache
from math import prod, factorial
from collections import defaultdict
import sympy as sp

# Polynomials are integer lists, constant coefficient first; [] denotes zero.
def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def add(p, r, sign=1):
    a = p[:] + [0]*max(0, len(r)-len(p))
    for j, v in enumerate(r):
        a[j] += sign*v
    return trim(a)

def shift(p, d):
    return [0]*d+p if p else []

def mul(p, r):
    if not p or not r:
        return []
    if len(p) > len(r):
        p, r = r, p
    a = [0]*(len(p)+len(r)-1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(r):
                a[i+j] += x*y
    return trim(a)

def exact(p, r):
    assert r
    a = p[:]
    b = [0]*max(0, len(a)-len(r)+1)
    for i in reversed(range(len(b))):
        b[i], rem = divmod(a[i+len(r)-1], r[-1])
        assert rem == 0
        if b[i]:
            for j, x in enumerate(r):
                a[i+j] -= b[i]*x
    assert not any(a)
    return trim(b)

def det(A):
    a = [row[:] for row in A]
    s = prev = 1
    for i in range(len(a)-1):
        if not a[i][i]:
            j = next((j for j in range(i+1,len(a)) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            s = -s
        pivot = a[i][i]
        for j in range(i+1,len(a)):
            for h in range(i+1,len(a)):
                a[j][h] = (pivot*a[j][h]-a[j][i]*a[i][h])//prev
        prev = pivot
    return s*a[-1][-1]

@cache
def schur(lam, k):
    # Recover S_i(q)=[z^i]s_lam(1,q,...,q^(k-1),z,zq,...,zq^(k-1)).
    n, l, v = sum(lam), len(lam), 2*k
    if l > v:
        return [[] for _ in range(n+1)]
    L = lam+(0,)*(v-l)
    dim, rem = divmod(prod(L[i]-L[j]+j-i for j in range(v) for i in range(j)),
                      prod(j-i for j in range(v) for i in range(j)))
    assert not rem
    bits = dim.bit_length()
    B = 1 << bits  # Each q-coefficient is a tableau count bounded by dim.
    A = [B**i for i in range(k)]
    vals = []
    for z in range(n+1):
        h = [1]+[0]*(lam[0]+l-1)
        for x in A+[z*t for t in A]:
            for j in range(1,len(h)):
                h[j] += x*h[j-1]
        vals.append(det([[h[t] if (t:=lam[i]-i+j)>=0 else 0
                          for j in range(l)] for i in range(l)]))
    newton = []
    for d in range(n+1):
        val, rem = divmod(vals[0], factorial(d))
        assert not rem
        newton.append(val)
        vals = [y-x for x,y in zip(vals, vals[1:])]
    acc = []
    for d in reversed(range(n+1)):
        a = [0]+acc
        for i,x in enumerate(acc):
            a[i] -= d*x
        a[0] += newton[d]
        acc = a
    assert acc == acc[::-1]
    result = []
    for x in acc:
        assert x >= 0
        p = []
        while x:
            p.append(x & (B-1))
            x >>= bits
        result.append(p)
    assert sum(map(sum,result)) == dim
    return result

@cache
def gauss(i,j):
    if min(i,j) == 0:
        return [1]
    return add(gauss(i,j-1), shift(gauss(i-1,j),j))

@cache
def kernel(w,k):
    # G=f_w P_(w), f_i=Gaussian(i+k-1,k-1), by Lemma 3.6.
    f = [gauss(i,k-1) for i in range(w+1)]
    g = [mul(f[i],f[w-i]) for i in range(w+1)]
    W = {0:[1]}
    for r in range(k):
        for e in (-1,1):
            V = W.copy()
            for j,p in W.items():
                V[j+e] = add(V.get(j+e,[]),shift(p,r),-1)
            W = V
    # T=G(1,z^-1) Delta(z); norm is CT_z G(1,z) T.
    T = {}
    for i,p in enumerate(g):
        for j,t in W.items():
            T[j-i] = add(T.get(j-i,[]),mul(p,t))
    norm = []
    for i,p in enumerate(g):
        norm = add(norm,mul(p,T.get(-i,[])))
    return T,norm,f[w]

@cache
def cell(mu,k):
    H,D = [1],0
    for i,row in enumerate(mu):
        for j in range(1,row+1):
            arm, leg = row-j, sum(s>=j for s in mu[i+1:])
            e = arm+1+k*leg
            # Multiply by [e]_q using a sliding sum.
            acc, new = 0,[]
            for t in range(len(H)+e-1):
                if t<len(H):
                    acc += H[t]
                if t>=e:
                    acc -= H[t-e]
                new.append(acc)
            H = new
            D += arm+k*(leg+1)-1
    return H,D

@cache
def normalized(mu,lam,k):
    # Cauchy: N=H_k(mu)[P_mu]s_lam[A_k Y]; extract by GL2 orthogonality.
    a,b = mu
    assert a+b == sum(lam)
    S = schur(lam,k)
    T,den,f = kernel(a-b,k)
    raw = []
    for j,t in T.items():
        i = b-j
        if 0<=i<len(S):
            raw = add(raw,mul(S[i],t))
    H,D = cell(mu,k)
    num = mul(f,raw)
    N = exact(mul(num,H),den)
    assert len(N)<=D+1
    padded = N+[0]*(D+1-len(N))
    assert padded == padded[::-1]
    return N,num,den

groups = defaultdict(list)
def record(group,tag,mu,lam,k):
    N,num,den = normalized(mu,lam,k)
    nz = [i for i,x in enumerate(N) if x]
    neg = [(i,x) for i,x in enumerate(N) if x<0]
    gaps = nz[-1]-nz[0]+1-len(nz) if nz else 0
    drops = sum(N[i]<N[i-1] for i in range(1,cell(mu,k)[1]//2+1)) if N else 0
    print(group,tag,"support", (nz[0],nz[-1]) if nz else None,
          "first",N[nz[0]:nz[0]+4] if nz else [],"gaps",gaps,
          "negative",len(neg),"midpoint_drops",drops,flush=True)
    if neg:
        print("CANDIDATE",mu,lam,k,neg[0],flush=True)
    groups[group].append((len(nz),len(neg),gaps,drops))
    return N

for k in (4,2,3):
    record("first" if k==4 else "first-control",(4,k),(10,8),(9,6,3),k)

for m in range(5,13):
    record("first",(m,4),(3*m-2,3*m-4),(3*m-3,2*m-2,m-1),4)

for m in (4,6,8):
    for u in (3,4,5):
        k = u+1
        lam = (m,)*(2*u-1)
        for h in range(1,m//2):
            mu = (u*m-h,(u-1)*m+h)
            eta = (2*m-h,m+h)
            red = normalized(eta,(m,)*3,k)[0]
            restored = shift(exact(mul(cell(mu,k)[0],red),cell(eta,k)[0]),
                             m*u*(u-2))
            direct = record("rectangle",(m,u,h),mu,lam,k)
            assert direct == restored
            assert not normalized(mu,lam,u)[0]

for r in range(2,9):
    mu,lam = (5*r,5*r),(2*r,)*4+(r+1,r-1)
    assert not normalized(mu,lam,3)[0]
    record("seed",r,mu,lam,4)

print("TOTALS: cases, nonzero coefficients, negatives, interior zeros, midpoint drops")
for name,rows in groups.items():
    print(name,len(rows),*[sum(col) for col in zip(*rows)])

q = sp.symbols("q")
def poly(p):
    return sp.Poly.from_list(p[::-1] or [0],q,domain=sp.ZZ)
for mu,lam,k in [((10,8),(9,6,3),4),((7,5),(4,4,4),4),
                 ((11,9),(4,)*5,4),((10,10),(4,4,4,4,3,1),4)]:
    N,num,den = normalized(mu,lam,k)
    rat = sp.cancel(poly(num).as_expr()/poly(den).as_expr())
    top,bot = sp.fraction(rat)
    print("EXACT N/H",mu,lam,k,sp.factor(top),"/",sp.factor(bot),
          "N(1)",sum(N),"maximum",max(N),flush=True)
```
