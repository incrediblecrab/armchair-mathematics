```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic

start = monotonic()
J = tuple(range(6))
rho = (0,0,1,4,9,15)
Z = (0,)*6
triples = tuple(combinations(J,3))
pairs = tuple(combinations(J,2))

def add(f,key,c):
    a = f.get(key,0)+c
    if a:
        f[key]=a
    else:
        f.pop(key,None)

def inc(a,j,k=1):
    return a[:j]+(a[j]+k,)+a[j+1:]

def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))

def wedge_sign(A,h):
    return (-1)**sum(i<h for i in A)

# v_1 times the slot polynomial prod_{i in roots}(Z_slot-z_i),
# applied to the two-mark source A. The output is a legal triple.
def relation(A,roots):
    g={}
    for h in J:
        if h in A or h in roots:
            continue
        S=tuple(sorted(A+(h,)))
        f={inc(Z,h,int(rho[h]!=0)):wedge_sign(A,h)}
        for i in roots:
            w={}
            for a,c in f.items():
                add(w,inc(a,h),c)
                add(w,inc(a,i),-c)
            f=w
        for a,c in f.items():
            add(g,(S,a),c)
    return g

# Position over term: smallest occupancy first, then z5 > ... > z0.
def priority(key):
    S,a=key
    return tuple(-s for s in S),a[::-1]

basis={S:[] for S in triples}
for S in triples:
    for j in S:
        A=tuple(i for i in S if i!=j)
        roots=tuple(i for i in J if i not in S and i<j)
        b=len(roots)+int(rho[j]!=0)
        g={k:wedge_sign(A,j)*v for k,v in relation(A,roots).items()}
        lt=(S,inc(Z,j,b))
        assert max(g,key=priority)==lt and g[lt]==1
        basis[S].append((j,b,g))

def axpy(f,g,shift,c):
    for (S,a),v in g.items():
        add(f,(S,plus(a,shift)),c*v)

def require_zero(f):
    while f:
        S,a=max(f,key=priority)
        c=f[S,a]
        for j,b,g in basis[S]:
            if a[j]>=b:
                axpy(f,g,inc(a,j,-b),-c)
                break
        else:
            raise AssertionError(("nonzero normal form",S,a,c))

ns=0
for S in triples:
    for (j,b,g),(h,d,w) in combinations(basis[S],2):
        f={}
        axpy(f,g,inc(Z,h,d),1)
        axpy(f,w,inc(Z,j,b),-1)
        require_zero(f)
        ns+=1

@lru_cache(None)
def elem(S,l):
    return tuple(tuple(int(j in K) for j in J) for K in combinations(tuple(i for i in J if i not in S),l))

def E(f,l):
    w={}
    for (S,a),c in f.items():
        for b in elem(S,l):
            add(w,(S,plus(a,b)),c)
    return w

ng=ne=0
for A in pairs:
    for k in range(1,7):
        f={}
        for h in J:
            if h not in A:
                add(f,(tuple(sorted(A+(h,))),inc(Z,h,k-int(rho[h]==0))),wedge_sign(A,h))
        require_zero(f.copy())
        ng+=1
        for l in (1,2,3):
            require_zero(E(f,l))
            ne+=1

# On the normalized triple module U_k = C_k + q L_k.
# The recurrence U_k - U_{k-1} E1 + U_{k-2} E2 - U_{k-3} E3
# is first order with a common shifted monomial factor on each f_S.
# At k=4, test its constant and all six Euler coefficients separately.
def U(f,k,linear):
    ans={}
    for (S,a),c in f.items():
        for j in J:
            extra=int(rho[j]==0) if j in S else k
            coeff=rho[j]+17*(a[j]+extra) if linear else 1
            add(ans,(S,inc(a,j,k)),c*coeff)
    return ans

nr=0
for S in triples:
    for a in (Z,)+tuple(inc(Z,j) for j in J):
        for linear in (False,True):
            w={}
            for l in range(4):
                axpy(w,U(E({(S,a):1},l),4-l,linear),Z,(-1)**l)
            require_zero(w)
            nr+=1

# The occupied-column annihilators which give the recurrence for EVERY k>=4.
na=0
for S in triples:
    I=tuple(i for i in J if i not in S)
    for j in S:
        g=relation(tuple(i for i in S if i!=j),I)
        assert {S0 for S0,a in g}=={S}
        require_zero(g)
        na+=1

print("Integer monic mixed Groebner generators:",sum(map(len,basis.values())))
print("Zero S-pair remainders:",ns)
print("Zero original mixed generator remainders through k=6:",ng)
print("Zero remainders for E1,E2,E3 on original generators:",ne)
print("Zero first-order recurrence remainders at k=4:",nr)
print("Verified occupied annihilators for arbitrary k>=4:",na)
print("seconds",round(monotonic()-start,2))
```
