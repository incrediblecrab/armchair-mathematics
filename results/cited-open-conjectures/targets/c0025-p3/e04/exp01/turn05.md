```python
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, lcm, prod
import numpy as np
from sympy import Matrix, divisors

# Recover individual projective semisimple classes, not just element orders.
# Their Jordan-series masses count every possible commuting unipotent part.
G = 2**36 * prod((4095, 513, 255, 63, 33))
Hfi = 2**17 * 3**9 * 5**2 * 7 * 11 * 13
Hd = 2**20 * 33 * prod(2**d-1 for d in (2,4,6,8))
A = 2*np.eye(6,dtype=np.int16)
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    A[i,j] = A[j,i] = -1
adj = [list(map(int,np.flatnonzero(row==-1))) for row in A]
theta = (1,2,3,2,1,2)
assert tuple(A@theta)==(0,0,0,0,0,1)
z = tuple(int(c)%3 for c in 3*Matrix(A.tolist()).inv()[:,0])
I = np.eye(6,dtype=np.int16)
S = []
for i in range(6):
    s = I.copy()
    s[i] -= A[i]
    S.append(s)

@lru_cache(None)
def alcove(m,v):
    x = [a%m for a in v]
    while True:
        for i,adj_i in enumerate(adj):
            a = 2*x[i]-sum(x[j] for j in adj_i)
            if a<0:
                x[i] -= a
                break
        else:
            a = x[5]-m
            if a<=0:
                d = gcd(m,*x)
                return (m//d,tuple(c//d for c in x))
            x = [c-a*b for c,b in zip(x,theta)]

@lru_cache(None)
def project(key):
    m,x = key
    return min(alcove(3*m,tuple(3*a+k*m*b for a,b in zip(x,z))) for k in range(3))

def power(key,i):
    m,x = key
    return project(alcove(m,tuple(i*a for a in x)))

root = np.array(theta,dtype=np.int16)
roots,todo = {tuple(root)},[root]
while todo:
    a = todo.pop()
    for s in S:
        b = s@a
        if tuple(b) not in roots:
            roots.add(tuple(b))
            todo.append(b)
assert len(roots)==72
rootrows = np.array(sorted(roots),dtype=np.int64)@A

W,todo = {I.tobytes()},[I]
while todo:
    a = todo.pop()
    for s in S:
        b = s@a
        if b.tobytes() not in W:
            W.add(b.tobytes())
            todo.append(b)
assert len(W)==51840
mass = Counter()
while W:
    w = np.frombuffer(W.pop(),dtype=np.int16).reshape(6,6)
    todo,count = [w],0
    while todo:
        a = todo.pop()
        count += 1
        for s in S:
            b = s@a@s
            if b.tobytes() in W:
                W.remove(b.tobytes())
                todo.append(b)
    M = -2*Matrix(w.tolist())-Matrix.eye(6)
    B = M.inv()
    m = lcm(*(int(x.q) for x in B))
    gens = [tuple(int(m*x)%m for x in B[:,i]) for i in range(6)]
    zero = (0,)*6
    pts,todo = {zero},[zero]
    while todo:
        x = todo.pop()
        for v in gens:
            y = tuple((a+b)%m for a,b in zip(x,v))
            if y not in pts:
                pts.add(y)
                todo.append(y)
    assert len(pts)==abs(int(M.det()))
    atom = Q(count,51840*len(pts))
    for x in pts:
        mass[project(alcove(m,x))] += atom
assert sum(mass.values())==1

order,cent,pure,sev = {},{},{},{}
for key,p in mass.items():
    m,v = key
    x = np.array(v,dtype=np.int64)
    n = m//gcd(m,*map(int,A@x))
    order[key] = n
    r = np.count_nonzero((rootrows@x)%m==0)
    # |unipotents in C(s)| = 2^r. Passing to the central quotient
    # does not change this count: extra centralizer components have order 3.
    c = Q(2**int(r),1)/p
    assert c.denominator==1 and G%c.numerator==0
    cent[key] = int(c)
    pure[key] = 1/c
    if n%7==0:
        sev[key] = min(power(key,(n//7)*i) for i in range(1,7))
for n in (7,11,13,17,19,33,35):
    print("order",n,"(centralizer, individual semisimple class size, full series mass):",
          sorted((cent[k],G//cent[k],mass[k]) for k in mass if order[k]==n))

target = Q(89,325)
def result(label,p):
    d = p*G
    assert d.denominator==1
    print(label, "certified count",d,"proportion",p,"325D-89|G| >=",325*d-89*G)

for n in (17,19,33):
    assert all(mass[k]==pure[k] for k in mass if order[k]==n)
assert {cent[k] for k in mass if order[k]==11}=={66}
normalizer = 10/sum(pure[k] for k in mass if order[k]==11)
assert normalizer==330
possible = [int(a) for a in divisors(gcd(int(normalizer),Hfi))
            if a%11==0 and (Hfi//a)%11==1]
assert possible==[110]
basefi = sum(mass[k] for k in mass if order[k] in (17,19,33))
result("Fi22: orders 17,19,33 alone",basefi)
result("F4: odd parts 11,19,33,35",
       sum(mass[k] for k in mass if order[k] in (11,19,33,35)))

# Both Fi22 and Omega^-_10(2) have Sylow 7 of order 7. Thus even mixed
# elements whose order is divisible by 7 must all use the same ambient
# conjugacy class of cyclic 7-subgroups if they meet a fixed stabilizer.
assert all(h%7==0 and h%49!=0 for h in (Hd,Hfi))
orbits = sorted(set(sev.values()))
assert len(orbits)==2
by7 = {t:sum(mass[k] for k in sev if sev[k]==t) for t in orbits}
for t,p in by7.items():
    print("cyclic 7-type with generator centralizer",cent[t],"mass",p,
          "odd parts",sorted({order[k] for k in sev if sev[k]==t}))
result("Fi22 incl. incompatible Sylow 7-type",basefi+min(by7.values()))

# The orthogonal subgroup contains an element of order 35 on 6+ perp 4-:
# use 7 on a 3-space plus its dual, and 5 in Omega^-_4(2) = A5.
allowed7 = {sev[k] for k in sev if order[k]==35}
assert len(allowed7)==1
# An order-11 matrix is irreducible in dimension 10 over F2, hence has
# odd centralizer in GL10(2). This excludes the even part of its series.
orthbase = sum(mass[k] for k in mass if order[k] in (13,19))
orthbase += sum(mass[k]-pure[k] for k in mass if order[k]==11)
result("Omega^-_10: odd parts 13,19; mixed 11; incompatible Sylow 7-type",
       orthbase+sum(by7[t] for t in orbits if t not in allowed7))
```
