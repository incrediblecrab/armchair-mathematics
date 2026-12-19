```python
from math import gcd
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from functools import lru_cache
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

N = 145926144000
cen = [N,24,24,96,48,7680,24,2160,245760,12,3840,15,300,40,1000,20,
       52,16,64,16,1024,20,20,29,29,28,28,28,28,116480,52,52,52,20,32,512]
ch1 = [783,0,0,3,0,15,0,0,15,0,15,0,3,0,8,0,3,1,3,1,-1,0,0,0,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
ch2 = [3276,-1,1,2,1,16,-1,9,76,1,4,-1,-4,1,1,1,0,0,0,0,4,-1,-1,-1,-1,0,0,0,0,0,0,0,0,0,2,8]
top = [
 [0,1,2,3,4,1,5,6,7,3,2,6,8,6,2,3,7,6,5,1,4,3,2,1],
 [0,9,4,10,7,9,8,9,7,10,4,9],
 [0,11,11,12,11,7,12,11,11,12,7,11,12,11,11],
 [0,15,13,15,14,5,13,15,14,15,8,15,14,15,13,5,14,15,13,15],
 [0]+[16]*12,
 [0,17,18,19,20,17,18,19,8,17,18,19,20,17,18,19],
 [0,21,13,22,14,10,13,22,14,21,8,21,14,22,13,10,14,22,13,21],
 [0,23,24,24,23,23,23,23,24,23,24,24,24,23,24,24,23,24,24,24,23,24,23,23,23,23,24,24,23],
 [0,25,26,27,26,28,26,29,26,28,26,27,26,25],
 [0,30,16,31,16,30,16,32,16,32,16,31,16,29,16,31,16,32,16,32,16,30,16,31,16,30],
 [0,33,12,33,12,29,12,33,12,33], [0,34,35,34,8,34,35,34]]
pm = {}
for row in top:
    m = len(row)
    for a,c in enumerate(row):
        p = [row[a*b % m] for b in range(m//gcd(m,a))]
        assert c not in pm or pm[c]==p
        pm[c] = p
D = len(cen)
assert set(pm)==set(range(D)) and sum(N//z for z in cen)==N
targets = {}
for c in sorted(i for i in pm if len(pm[i]) in (10,20)):
    roots = [(d,pm[d].index(c)) for d in [c]+[j for j in range(D) if j!=c] if c in pm[d]]
    ts = {}
    for d,a in roots:
        p = pm[d]
        for b,h in enumerate(p[1:],1):
            ts.setdefault(h,(d,a,b))
    targets[c] = ts
    local = [(b,h,sum(q==c and pm[c][(j+b)%len(pm[c])]==c for j,q in enumerate(pm[c])))
             for b,h in enumerate(pm[c][1:],1)]
    print("Ru",c,"roots",roots,"targets",list(ts),
          "first positive within <s> (b,h,lower bound)",next(z for z in local if z[2]),flush=True)

def units(m): return [a for a in range(m) if gcd(a,m)==1]
@lru_cache(None)
def ram(m,k):
    g = gcd(m,k)
    return int(sp.mobius(m//g)*sp.totient(m)/sp.totient(m//g))
def num(x):
    p,q = x.as_numer_denom()
    return int(p) if q==1 else Q(int(p),int(q))
t = sp.Symbol("t")
@lru_cache(None)
def cycl(m):
    f = sp.Poly(sp.cyclotomic_poly(m,t),t)
    a = sp.Poly(1,t)
    z = sp.Poly(t,t)
    cols = []
    for _ in range(m):
        cols.append([int(a.nth(j)) for j in range(f.degree())])
        a = (a*z).rem(f)
    return sp.Matrix(cols).T

pack,where = {},{}
grams = []
offset = 0
for r in range(D):
    if r in where: continue
    m = len(pm[r])
    for a in units(m): where[pm[r][a]] = (r,a)
    F = cycl(m)
    fixed = [a for a in units(m) if pm[r][a]==r]
    B = sp.Matrix.hstack(*(sum((F[:,a*j%m] for a in fixed),sp.zeros(F.rows,1))
                           for j in range(m)))
    B = B[:,list(B.rref()[1])]
    piv = list(B.T.rref()[1])
    d = len(piv)
    assert d==len({pm[r][a] for a in units(m)})
    E = B*B.extract(piv,range(d)).inv()
    pos = list(range(offset,offset+d))
    pack[r] = (m,F,piv,E,pos)
    G = sp.Matrix(F.rows,F.rows,lambda i,j:ram(m,int(i-j)))
    grams.append(E.T*G*E*sp.Rational(d,F.rows*cen[r]))
    offset += d
W = sp.diag(*grams)
assert offset==D and W.shape==(D,D)
def rational(v):
    return tuple(v[r]*int(j==0) for r,(_,_,piv,_,_) in pack.items() for j in piv)
one = rational([1]*D)
seed = [one,rational(ch1),rational(ch2)]
assert sp.Matrix(seed)*W*sp.Matrix(seed).T==sp.eye(3)

# Cyclic induction supplies actual characters, including nonrational ones.
for s in pack:
    n = len(pm[s])
    for k in range(n):
        out = []
        for r,(m,F,piv,E,pos) in pack.items():
            js = [a for a,c in enumerate(pm[s]) if c==r]
            assert all(a*m%n==0 for a in js)
            v = sum((F[:,k*(a*m//n)%m] for a in js),sp.zeros(F.rows,1))*sp.Rational(cen[r],n)
            assert all(q.is_Integer for q in v)
            out.extend(int(v[j]) for j in piv)
        seed.append(tuple(out))

prod = [[] for _ in range(D)]
for r,(m,F,piv,E,pos) in pack.items():
    for i,ii in enumerate(pos):
        for j,jj in enumerate(pos):
            v = sum((E[k,i]*E[l,j]*F[:,(k+l)%m]
                     for k in range(F.rows) if E[k,i]
                     for l in range(F.rows) if E[l,j]),sp.zeros(F.rows,1))
            for u,uu in zip(piv,pos):
                if v[u]: prod[uu].append((ii,jj,num(v[u])))
def product(x,y):
    return tuple(sum(f*x[i]*y[j] for i,j,f in row) for row in prod)
@lru_cache(None)
def adams(k):
    result = [[] for _ in range(D)]
    for r,(m,F,piv,E,pos) in pack.items():
        s,a = where[pm[r][k%m]]
        n,_,_,U,src = pack[s]
        for j,jj in enumerate(src):
            v = sum((U[l,j]*F[:,l*(m//n)*a%m] for l in range(U.rows) if U[l,j]),
                    sp.zeros(F.rows,1))
            for u,uu in zip(piv,pos):
                if v[u]: result[uu].append((jj,num(v[u])))
    return result
def exterior(x,kmax):
    out = [one,x]
    ad = [None,x]+[tuple(sum(f*x[j] for j,f in row) for row in adams(k))
                    for k in range(2,kmax+1)]
    for k in range(2,kmax+1):
        ps = [product(out[k-i],ad[i]) for i in range(1,k+1)]
        v = tuple(sum((-1)**i*a for i,a in enumerate(vals)) for vals in zip(*ps))
        assert all(a%k==0 for a in v)
        out.append(tuple(int(a//k) for a in v))
    return out[2:]
for x in seed[1:3]: seed.extend(exterior(x,10))

# Use the character inner product for LLL, not the Euclidean metric on values.
def reduce(basis):
    G = basis*W*basis.T
    assert all(v.is_Integer for v in G)
    order = sorted(range(D),key=lambda j:G[j,j])
    X = [list(map(int,basis.row(i))) for i in order]
    g = [[int(G[i,j]) for j in order] for i in order]
    mu = [[Q(0) for j in range(D)] for i in range(D)]
    B = []
    for i in range(D):
        for j in range(i):
            mu[i][j]=(g[i][j]-sum(mu[i][a]*mu[j][a]*B[a] for a in range(j)))/B[j]
        B.append(Q(g[i][i])-sum(mu[i][a]**2*B[a] for a in range(i)))
        assert B[-1]>0
    k = 1
    while k<D:
        for j in range(k-1,-1,-1):
            q = round(mu[k][j])
            if q:
                X[k]=[a-q*b for a,b in zip(X[k],X[j])]
                for i in range(j): mu[k][i]-=q*mu[j][i]
                mu[k][j]-=q
        u=mu[k][k-1]
        if B[k]>=(Q(99,100)-u*u)*B[k-1]:
            k+=1
            continue
        X[k],X[k-1]=X[k-1],X[k]
        mu[k][:k-1],mu[k-1][:k-1]=mu[k-1][:k-1],mu[k][:k-1]
        v=B[k]+u*u*B[k-1]
        mu[k][k-1]=s=u*B[k-1]/v
        B[k],B[k-1]=B[k]*B[k-1]/v,v
        for i in range(k+1,D):
            t0=mu[i][k]
            mu[i][k]=mu[i][k-1]-u*t0
            mu[i][k-1]=t0+s*mu[i][k]
        k=max(1,k-1)
    return sp.Matrix(X)

M = sp.Matrix(list(dict.fromkeys(seed))).T
ix = list(M.rref()[1])
assert len(ix)==D
det = abs(int(M[:,ix].det(method="domain-ge")))
prev = None
for step in range(5):
    H = hermite_normal_form(M,D=det)
    det = abs(int(H.det()))
    X = reduce(H.T)
    G = X*W*X.T
    good = [i for i in range(D) if G[i,i]==1]
    print("Ru lattice",step,"squared index",G.det(method="domain-ge"),
          "certified irreducibles",len(good),"norms",sorted(map(int,G.diagonal())),flush=True)
    if len(good)==D or prev==det: break
    prev = det
    rows = [tuple(map(int,X.row(i))) for i in range(D)]
    extra = {product(a,b) for a,b in combinations_with_replacement(rows,2)}
    for a in rows: extra.update(exterior(a,6))
    M = sp.Matrix(rows+sorted(extra)).T

irr = [tuple(int(sp.sign(X[i,0]))*int(v) for v in X.row(i)) for i in good]
assert all(v[0]>0 for v in irr) and sp.Matrix(irr)*W*sp.Matrix(irr).T==sp.eye(len(irr))
print("Certified irreducible degrees",sorted(v[0] for v in irr),flush=True)

@lru_cache(None)
def at(v,c,n):
    r,a = where[c]
    m,F,piv,E,pos = pack[r]
    assert n%m==0
    co = E*sp.Matrix([v[i] for i in pos])
    return tuple((j*(n//m)*a%n,num(q)) for j,q in enumerate(co) if q)
def avg(v,c,h,n):
    a,b = at(v,c,n),at(v,h,n)
    return Q(sum(x*y*z*ram(n,(i-j-k)%n) for i,x in a for j,y in a for k,z in b),
             int(sp.totient(n)))
for c,ts in targets.items():
    n = len(pm[c])
    accounted = sum(avg(v,c,0,n)/v[0] for v in irr)
    print("Column",c,"squared norm accounted for",accounted,"of",cen[c],flush=True)
    if accounted!=cen[c]: continue
    for h,(d,a,b) in sorted(ts.items(),key=lambda z:(len(pm[z[0]]),z[0])):
        k = Q(N,cen[c]**2)*sum(avg(v,c,h,len(pm[d]))/v[0] for v in irr)
        assert k.denominator==1 and 0<=k<=N//cen[c]
        if k:
            print("EXACT",("Ru",c,d,a,b,h,int(k)),flush=True)
            break
    else:
        print("SURVIVOR",c,flush=True)
if len(irr)<D:
    print("Residual virtual rows (degree, norm, inner products with other residual rows):")
    bad = [i for i in range(D) if i not in good]
    for i in bad:
        print(int(X[i,0]),int(G[i,i]),[int(G[i,j]) for j in bad])
```
