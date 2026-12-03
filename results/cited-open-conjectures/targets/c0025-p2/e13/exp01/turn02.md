```python
from fractions import Fraction as F
from math import gcd
from collections import Counter
import numpy as np
from sympy import symbols, expand

X = symbols("X")
# Lower bound for the (2,1)-torus contribution minus 2/7,
# multiplied by 14*(q^2-1), with q=7+X.
print("tail polynomial:", expand((3*X**2-7*X-52).subs(X, X+7)))
for e in (1, -1):
    for q in (2, 3, 4, 5):
        if (e,q) == (-1,2):
            continue
        d = gcd(3,q-e)
        t = (q*q+e*q+1)//d
        u, b = (q*q-1)//d, (q-e)//d
        omitted = [i for i in range(u) if i*b % u and (3*t) % (u//gcd(i,u))]
        mixed = F(len(omitted),2*u)
        j = gcd(3,u)
        assert gcd(t,u) == 1 and len(omitted) == u-b-j+gcd(b,j)
        print("mixed torus", e,q,"t,u,b =",t,u,b,"omitted mass",mixed)

# The remaining unitary Singer-normalizer case q=4: enumerate PSU3(4)
# in its Bruhat cells B and BwU, and test membership class by class.
q, Q = 4, 16
def fm(a,b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a <<= 1
        if a & 16:
            a ^= 0b10011
        b >>= 1
    return v
M = np.array([[fm(i,j) for j in range(Q)] for i in range(Q)], dtype=np.uint8)
def pw(x,n):
    y = 1
    for _ in range(n):
        y = M[y,x]
    return y
inv = np.array([pw(x,14) for x in range(Q)])
bar = np.array([pw(x,4) for x in range(Q)])
def mm(A,B):
    return (M[A[..., :,0,None],B[...,None,0,:]] ^
            M[A[..., :,1,None],B[...,None,1,:]] ^
            M[A[..., :,2,None],B[...,None,2,:]])
def key(A):
    return A.reshape(-1,9) @ (16**np.arange(9,dtype='int64'))
I = np.eye(3,dtype=np.uint8)
J = I[::-1]
U = []
for b in range(Q):
    for c in range(Q):
        if c ^ bar[c] ^ M[b,bar[b]] == 0:
            A = I.copy()
            A[0,1],A[1,2],A[0,2] = bar[b],b,c
            U.append(A)
U = np.array(U)
T = np.array([np.diag([a,pw(a,3),inv[bar[a]]]) for a in range(1,Q)],dtype=np.uint8)
B = mm(T[:,None],U).reshape(-1,3,3)
Bw = mm(B,J)
G = np.concatenate([B]+[mm(Bw,y) for y in U])
G = G[np.argsort(key(G))]
keys = key(G)
n = len(G)
assert n == len(np.unique(keys)) == q**3*(q**3+1)*(q*q-1)
Gi = bar[G.swapaxes(1,2)[...,::-1,::-1]]
assert np.all(mm(G,Gi) == I)
def ids(A):
    k = key(A)
    i = np.searchsorted(keys,k)
    assert np.all(keys[i] == k)
    return i
def conj(i):
    return ids(mm(mm(Gi,G[i]),G))
one = ids(I)[0]
def powers(i):
    s, v = [one], i
    while v != one:
        s.append(v)
        v = ids(mm(G[v],G[i]))[0]
    return s
labels = np.full(n,-1)
rows, reps = [], []
for i in range(n):
    if labels[i] >= 0:
        continue
    C = np.unique(conj(i))
    assert np.all(labels[C] < 0) and n % len(C) == 0
    labels[C] = len(rows)
    rows.append((len(powers(i)),n//len(C)))
    reps.append(i)
i = reps[next(j for j,(o,c) in enumerate(rows) if o == 13)]
N = np.flatnonzero(np.isin(conj(i),powers(i)))
assert len(N) == 39 and sum(n//c for _,c in rows) == n
hit = set(labels[N])
out = Counter(row for j,row in enumerate(rows) if j not in hit)
D = sum(m*(n//c) for (o,c),m in out.items())
print("PSU3(4)/N:", "degree",n//len(N),"classes",len(rows),
      "omitted (order,centralizer):multiplicity",sorted(out.items()),
      "D",D,"delta",F(D,n),"gap above target", F(D,n)-F(89,325))
```
