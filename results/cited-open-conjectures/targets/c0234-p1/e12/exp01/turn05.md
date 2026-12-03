```python
from math import comb
from itertools import zip_longest
from functools import lru_cache
import numpy as np
import sympy as S
from sympy.polys.fields import field

# Recover the characteristic-three letters, but verify the walk using only
# polynomials, independently of equality tests between SymPy fractions.
K,d = field("d", S.GF(3))
o,z = K.one,K.zero
c = lambda n: K(n % 3)
s = d*d
e = [o]
for j in range(1,9):
    quad = sum((e[i]*e[j-i] for i in range(1,j)), z)
    lin = sum((c(comb(10,j-i))*e[i] for i in range(j)), z)
    e.append(-(s*quad+(o-s)*lin)/(o+s))
E = [sum((c((-1)**(j-i)*comb(j,i))*e[j] for j in range(i,9)), z)
     for i in range(9)]
P = [c((-1)**i*comb(9,i)) for i in range(10)]
D = [d*x+(o-d*E[0])*y for x,y in zip(E+[z],P)]
A = D+[(o-s)/d]
back = []
for j in range(20,0,-1):
    assert (len(A),len(P)) == (j//2+1,(j+1)//2)
    assert A[-1].numer and P[-1].numer
    if j%2:
        t = P[-1]/A[-1]
        P = [x-t*y for x,y in zip(P[:-1],A)]
    else:
        t = A[-1]/P[-1]
        A = [A[0]]+[x-t*y for x,y in zip(A[1:-1],P)]
    back.append(t)
assert not P and len(A)==1 and A[0].numer == A[0].denom
w = back[::-1]

ring = d.numer.ring
T, = ring.gens
basis = (T,T-1,T+1,T*T+1)
records = []
for t in w:
    v = [0]*4
    for sign,f in ((1,t.numer),(-1,t.denom)):
        for g,m in f.factor_list()[1]:
            v[basis.index(g.monic())] += sign*m
    u = int(t.numer.LC)*pow(int(t.denom.LC)%3,-1,3)%3
    assert u in (1,2)
    records.append((u,*v))

# A single common scalar H clears all letter denominators. Every factor
# of H and of the scaled letters is in the displayed four-element basis.
h = [max(0,-min(r[i+1] for r in records)) for i in range(4)]
def powers(exp):
    f = ring.one
    for g,n in zip(basis,exp):
        assert n >= 0
        f = f*g**n
    return f
H = powers(h)
half = []
for t,(u,*v) in zip(w,records):
    f = powers([a+b for a,b in zip(h,v)])*u
    assert f*t.denom == H*t.numer
    dense = [0]*(int(f.degree())+1)
    for (i,),a in f.items():
        dense[i] = int(a)%3
    half.append(tuple(dense))
print("basis: T,T-1,T+1,T^2+1; H exponents:",h)
print("unscaled letters as (unit, four signed exponents):",records,flush=True)

def trim(v):
    while v and v[-1]==0:
        v.pop()
    return tuple(v)

def add(a,b):
    return trim([(x+y)%3 for x,y in zip_longest(a,b,fillvalue=0)])

def sub(a,b):
    return trim([(x-y)%3 for x,y in zip_longest(a,b,fillvalue=0)])

@lru_cache(maxsize=4096)
def mul(a,b):
    if not a or not b:
        return ()
    return trim((np.convolve(np.asarray(a,dtype=np.int64),
                             np.asarray(b,dtype=np.int64))%3).tolist())

word = half+[sub((),t) for t in half]
L,R = [()]*37,[()]*37
seen = [[set(),set()] for _ in (35,36)]
max_degree = 0
for j,t in enumerate(word):
    assert t
    side = j%2
    V,U = (R,L) if side else (L,R)
    for idx,k in enumerate((35,36)):
        seen[idx][side].add(tuple(V[:k+1]))
    V[0] = add(V[0],t)
    for i in range(2,37):
        rhs = mul(R[0],L[i-2]) if i%4>=2 else mul(L[0],R[i-2])
        V[i] = sub(rhs,U[i])
        if i==2 and not side:
            L[1] = L[2]
    assert L[1]==L[2] and not R[1]
    for i in range(2,37):
        rhs = mul(R[0],L[i-2]) if i%4>=2 else mul(L[0],R[i-2])
        assert add(L[i],R[i]) == rhs, (j+1,i)
    max_degree = max(max_degree, max(map(len,V))-1)
counts = [tuple(map(len,row)) for row in seen]
print("F3[T] scaled replay: nonzero terminal coordinates",sum(bool(v) for v in L+R),
      "distinct per part at 35,36",counts,"max intermediate degree",max_degree)
assert not any(L+R) and counts == [(20,20),(20,20)]
```
