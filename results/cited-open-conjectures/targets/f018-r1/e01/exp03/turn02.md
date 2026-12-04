```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb

T = ((1,8),(1,7),(2,7),(2,6),(3,6),(3,5))
zero = (0,)*6
v = (0,1,0,-1,0,1)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def mul(A,B):
    C = Counter()
    for a,x in A.items():
        for b,y in B.items():
            C[add(a,b)] += x*y
    return C

@cache
def chord(i,j):
    if i>j: return chord(j,i)
    if j-i in (1,8): return {zero:1}
    if (i,j) in T:
        return {tuple(int(t==(i,j)) for t in T):1}
    for k,(a,b) in enumerate(T):
        if i<a<j<b or a<i<b<j:
            C = mul(chord(i,a),chord(j,b)) + mul(chord(i,b),chord(j,a))
            e = tuple(int(s==k) for s in range(6))
            return {sub(h,e):n for h,n in C.items()}
    raise AssertionError((i,j))

def heights(i,j):
    H = {(-b+d-f,a,-d+f,c-a,-f,e-c+a):n
         for (a,b,c,d,e,f),n in chord(i,j).items()}
    low = tuple(map(min,zip(*H)))
    return {sub(h,low):n for h,n in H.items()}

I,J,K = heights(0,4),heights(0,5),heights(1,4)
assert I == {h:1 for h in product(range(2),repeat=6)
             if h[0]>=h[1]<=h[2]>=h[3]<=h[4]>=h[5]}
assert J == {h:n for h,n in I.items() if h[5]==0}
assert K == {h:n for h,n in I.items() if h[0]==0}
print("Ptolemy: p05 forbids the last bit, p14 forbids the first bit, on distinct labeled copies.")

# N=m+2 unrestricted labeled paths, then impose the two endpoint exclusions.
# M is the independent-exclusions estimate; rho is its relative correction.
def closed(N,h):
    a,b,c,d,e,z = h
    F = (comb(N,a)*comb(a,b)*comb(N-b,c-b)*
         comb(c,d)*comb(N-d,e-d)*comb(e,z))
    M = Fraction(F*(N-a)*(N-z),N*N)
    rho = (Fraction(0) if 0 in h or N in h else
           Fraction(b*d*z*(N-c)*(N-e),(N-1)*(N-b)*(N-d)*(N-z)*c*e))
    C = M*(1-rho)
    assert C.denominator==1 and 0<=C<=M
    return C.numerator,M,rho

D = mul(J,K)
for m in range(7):
    N = m+2
    checked = active = 0
    worst = None
    for a,c,e in product(range(N+1),repeat=3):
        for b,d,z in product(range(min(a,c)+1),range(min(c,e)+1),range(e+1)):
            h = (a,b,c,d,e,z)
            C,M,rho = closed(N,h)
            assert C==D[h],(m,h,C,D[h])
            checked += 1
            left,right = sub(h,v),add(h,v)
            u,w = D[left],D[right]
            if not u*w: continue
            active += 1
            L = N-min(b,d,z)
            Ml,Mr = closed(N,left)[1],closed(N,right)[1]
            assert rho < Fraction(1,L+1)
            assert M*M >= Ml*Mr*Fraction(L+1,L)**3
            ratio = Fraction(C*C,u*w)
            assert ratio > Fraction(L+1,L)
            if worst is None or ratio<worst[0]:
                worst = ratio,h,(u,C,w)
    print("m",m,"feasible heights checked",checked,"positive-endpoint tests",active,
          "minimum ratio, height, triple:",worst,flush=True)
    if m<6: D=mul(D,I)
```
