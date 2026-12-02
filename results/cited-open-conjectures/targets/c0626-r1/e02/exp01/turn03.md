```python
from itertools import combinations_with_replacement, product
from collections import Counter
from math import comb, gcd, lcm, prod
import numpy as np

# Sparse strict constructions in H=C_3^7 x C_15. Unlike the preceding
# search, all seven doubled axes and every filler START in one fiber.
# Allow arbitrarily many copies of two exceptional types, up to d=15.
# Every unordered pair of short columns is covered up to a common row
# permutation (the two marker types themselves are kept labeled).
n, r, M, m, L = 3, 7, 15, 5, 29
rows = np.array(list(combinations_with_replacement(range(9), r)), dtype=np.int16)
T, U = rows // n, rows % n
nh = len(rows)
hidx = np.arange(nh)
I, J = np.indices((n, n))
A = np.empty((n, n, nh), dtype=np.int16)
for i, j in product(range(n), repeat=2):
    A[i,j] = ((i*T + j*U) % n).sum(axis=1)

# Q[h,i,j] = largest number of zeros among seven v_l with
# sum v_l*(T_l,U_l)=(i,j). Needed for the true maximum over ALL pi.
Q = np.full((nh,n,n), -100, dtype=np.int16)
Q[:,0,0] = 0
for t,u in zip(T.T,U.T):
    P = Q.copy()
    for i,j in product(range(n), repeat=2):
        Q[:,i,j] = np.maximum.reduce([
            P[:,i,j]+1,
            P[hidx,(i-t)%n,(j-u)%n],
            P[hidx,(i-2*t)%n,(j-2*u)%n]])
totT, totU = T.sum(axis=1)%n, U.sum(axis=1)%n
nonzeroT, nonzeroU = T.any(axis=1), U.any(axis=1)

def fiber_scores(h, a, b, F, z, w):
    # Terms: F*(0,1), 2*(e_l,1) for each l,
    # a*(-T,z), b*(-U,w). Mod 5 a fiber uses a single nonzero tag s.
    # Mod 3 write pi=alpha.x + beta*y and v_l=alpha_l-(1-beta).
    q = Q[h]
    ans = np.zeros(len(h), dtype=np.int16)
    fullT = np.where(nonzeroT[h], lcm(3,M//gcd(z,M)), M//gcd(z,M)) == M
    fullU = np.where(nonzeroU[h], lcm(3,M//gcd(w,M)), M//gcd(w,M)) == M
    for s in {1,z%m,w%m} - {0}:
        axis = np.where(q>=0, 2*q if s==1 else 0, -100)
        for beta in range(n):
            ta = (beta*z-1-(1-beta)*totT[h])%n
            tb = (beta*w-1-(1-beta)*totU[h])%n
            score = axis + F*int(s==1 and beta==1)
            if z%m==s:
                score = score + a*((I==ta[:,None,None]) & fullT[:,None,None])
            if w%m==s:
                score = score + b*((J==tb[:,None,None]) & fullU[:,None,None])
            ans = np.maximum(ans,score.max(axis=(1,2)))
    return ans

X,Y = np.ogrid[:M,:1+M//2]
base = A[X%n,Y%n]
caps = [(a,b,M-a-b) for b in range(1,1+M//2) for a in range(b,M-b+1)]
hist, by_d = Counter(), {}
best, witness = -1, None
for z,w in product(range(M),repeat=2):
    # Once marker counts x,y are fixed, the forced counts on the axes
    # are (x*T_l+y*U_l) mod 3. need[x,y,h] is the least number of
    # fillers closing this choice to an H-zero sum. Prefix minima test
    # all submultiplicities exactly, including the case F=0.
    need = (-base-(X*z+Y*w)[:,:,None])%M
    need[0,0] = M
    np.minimum.accumulate(need,axis=0,out=need)
    np.minimum.accumulate(need,axis=1,out=need)
    for a,b,F in caps:
        h = np.flatnonzero(need[a,b]>F)
        if not len(h):
            continue
        scores = fiber_scores(h,a,b,F,z,w)
        vals, counts = np.unique(scores,return_counts=True)
        hist.update(dict(zip(map(int,vals),map(int,counts))))
        d = a+b
        cnt, peak = by_d.get(d,(0,-1))
        by_d[d] = cnt+len(h), max(peak,int(scores.max()))
        p = int(scores.argmax())
        if int(scores[p]) > best:
            best = int(scores[p])
            witness = (int(h[p]),a,b,F,z,w)

print("row profiles",nh,"marker capacity pairs",len(caps),
      "labeled configurations tested",nh*len(caps)*M**2)
print("strict profiles by d: (count,exact maximum fiber)",sorted(by_d.items()))
print("histogram of exact maximum fibers",sorted(hist.items()))
if witness is not None:
    h,a,b,F,z,w = witness
    t,u = tuple(map(int,T[h])),tuple(map(int,U[h]))
    indexed = 0
    for x,y in product(range(a+1),range(b+1)):
        k = [(x*i+y*j)%n for i,j in zip(t,u)]
        f = (-x*z-y*w-sum(k))%M
        if f<=F:
            indexed += comb(a,x)*comb(b,y)*comb(F,f)*prod(comb(2,i) for i in k)
    assert indexed==1
    print("best",best,"of",L,"(T,U,a,b,F,z,w)",(t,u,a,b,F,z,w),
          "indexed nonempty H-zero sums",indexed-1)
```
