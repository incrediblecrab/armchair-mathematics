```python
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import factorial, prod
import base64, json, zlib
import sympy as sp

# The size-18 forced-root pair in the log with midpoint (31k+34)/2.
mu, lam = (8, 7, 3), (3,)*6
n = sum(mu)
cells = [(r-j, 1+sum(s >= j for s in mu[i+1:]))
         for i,r in enumerate(mu) for j in range(1,r+1)]
A, B = sum(a for a,b in cells), sum(b for a,b in cells)
assert (n,A,B) == (18,52,31)
print("pair, arm sum, leg-plus-one sum:", mu, lam, A, B, flush=True)

# From Cauchy: F = c'_mu [P_mu(Y)] s_lam[Y(1-t)/(1-q)], with three Y variables.
# Dual Jacobi-Trudi gives det(e_{6-i+j}); E_r=e_r[(1-t)/(1-q)].
# Precompute each needed monomial coefficient as a signed sum of products of E_r.
I = sorted((x,n-x-z,z) for x in range(mu[0],n+1) for z in range(mu[2]+1)
           if x >= n-x-z >= z)
idx = {v:i for i,v in enumerate(I)}
assert I[0] == mu
S = list(permutations(range(3)))
def sign(s):
    return (-1)**sum(s[i]>s[j] for i in range(len(s)) for j in range(i+1,len(s)))
@cache
def triples(r):
    return [(a,b,r-a-b) for a in range(r+1) for b in range(r-a+1)]
forms = [Counter() for v in I]
for s in S:
    r = [6-i+s[i] for i in range(3)]
    for u,v,w in product(*(triples(m) for m in r)):
        col = tuple(map(sum,zip(u,v,w)))
        if col in idx:
            key = tuple(sorted(x for x in u+v+w if x))
            forms[idx[col]][key] += sign(s)
keys = sorted({key for f in forms for key,z in f.items() if z})
kn = {key:i for i,key in enumerate(keys)}
forms = [[(kn[key],z) for key,z in f.items() if z] for f in forms]

# Compute [s_rho]m_nu and [s_rho]D m_nu by extracting Y^(rho+(2,1,0))
# after multiplying by the Vandermonde. D is the first Macdonald operator.
M, D = [], []
pairs = [(0,1),(0,2),(1,2)]
for vi,nu in enumerate(I):
    m, d = Counter(), Counter()
    for alpha in set(permutations(nu)):
        for picks in product((0,1), repeat=3):
            selected = [pp[b] for pp,b in zip(pairs,picks)]
            rho = tuple(alpha[i]+selected.count(i)-(2-i) for i in range(3))
            if rho not in idx: continue
            l = idx[rho]
            sg = (-1)**sum(picks)
            m[l] += sg
            for i in range(3):
                d[l,alpha[i],selected.count(i)] += sg
    assert m[vi] == 1
    assert all(l<=vi for l,z in m.items() if z)
    assert all(l<=vi for (l,a,b),z in d.items() if z)
    M.append([(l,z) for l,z in m.items() if z])
    D.append([(l,a,b,z) for (l,a,b),z in d.items() if z and l<vi])

# Exact interpolation, not a probabilistic modular test. By (2.5), q-degree <= A
# and t-degree <= B. Six-variable alternant extraction bounds every signed
# coefficient by 6! * 12^18 (twelve signed letters). One larger prime suffices.
step = A+1
L = 1 << (A+step*B).bit_length()
bound = factorial(6)*12**18
p = ((2*bound)//L+1)*L+1
while not sp.isprime(p): p += L
g = 2
while pow(pow(g,(p-1)//L,p),L//2,p)==1: g+=1
root = pow(g,(p-1)//L,p)
assert L>A+step*B and p>2*bound
def value(q):
    t = pow(q,step,p)
    qp = [pow(q,i,p) for i in range(n+2)]
    tp = [pow(t,i,p) for i in range(4)]
    E = [1]
    for r in range(1,9):
        E.append(E[-1]*(qp[r-1]-t)*pow(1-qp[r],-1,p)%p)
    ek = [prod(E[r] for r in key)%p for key in keys]
    eig = [(qp[x]*tp[2]+qp[y]*t+qp[z])%p for x,y,z in I]
    # ell is the left eigenfunctional [P_mu], evaluated on Schur functions.
    ell, fm = [1], [1]
    for i in range(1,len(I)):
        inherited = sum(z*ell[l] for l,z in M[i] if l<i)
        action = sum(z*qp[a]*tp[b]*ell[l] for l,a,b,z in D[i])
        ell.append((eig[0]*inherited-action)*pow(eig[i]-eig[0],-1,p)%p)
        fm.append((inherited+ell[-1])%p)
    projection = sum(v*sum(z*ek[u] for u,z in f) for v,f in zip(fm,forms))%p
    return projection*prod((1-qp[a+1]*tp[b-1])%p for a,b in cells)%p

# Use a coset disjoint from all eigenvalue collisions and principal-specialization poles.
coset = 2
while True:
    pts = [coset*pow(root,j,p)%p for j in range(L)]
    def regular(q):
        ev = [sum(pow(q,x+step*(2-i),p) for i,x in enumerate(v))%p for v in I]
        return ev[0] not in ev[1:] and all(pow(q,r,p)!=1 for r in range(1,9))
    if all(map(regular,pts)): break
    coset+=1
v = list(map(value,pts))
def fft(v,w):
    if len(v)==1: return v
    x,y = fft(v[::2],w*w%p), fft(v[1::2],w*w%p)
    z = [a*b%p for a,b in zip(y,(pow(w,j,p) for j in range(len(y))))]
    return [(a+b)%p for a,b in zip(x,z)]+[(a-b)%p for a,b in zip(x,z)]
coef = fft(v,pow(root,-1,p))
ci,li = pow(coset,-1,p),pow(L,-1,p)
for i in range(L):
    a = coef[i]*li%p
    coef[i] = a if a<=p//2 else a-p
    li = li*ci%p
assert not any(coef[A+step*B+1:]) and max(map(abs,coef))<=bound
F = [coef[i*step:(i+1)*step] for i in range(B+1)]
assert all(F[i][a]==F[B-i][A-a] for i in range(B+1) for a in range(A+1))

# Independent c=[s_lam]e_{mu'}=K_{lam',mu'}, by horizontal-strip chains.
content = tuple(sum(r>=j for r in mu) for j in range(1,mu[0]+1))
@cache
def kostka(v,i):
    if i==0: return int(not any(v))
    return sum(kostka(u,i-1) for u in product(*(range(low,high+1)
               for low,high in zip(v[1:]+(0,),v))) if sum(v)-sum(u)==content[i-1])
c = kostka((6,6,6),len(content))
at1 = [c]
for _,b in cells:
    s = at1+[0]*b
    for i,z in enumerate(at1): s[i+b]-=z
    at1 = s
assert list(map(sum,F))==at1
for k in (1,2):
    specialized = [0]*(A+B*k+1)
    for i,row in enumerate(F):
        for a,z in enumerate(row): specialized[i*k+a]+=z
    assert not any(specialized)
print("interpolation prime, grid size, coset, projection dimension:",p,L,coset,len(I))
print("c, leg+1 histogram, nonzero F terms, max abs coefficient:",
      c,sorted(Counter(b for a,b in cells).items()),sum(z!=0 for row in F for z in row),
      max(abs(z) for row in F for z in row))
print("F(q,0), nonzero (degree,coefficient):",[(a,z) for a,z in enumerate(F[0]) if z])
# Lossless data for the Bernstein certificates in the next run: rows are t-layers.
print("F85:",base64.b85encode(zlib.compress(json.dumps(F,separators=(',',':')).encode(),9)).decode())
```
