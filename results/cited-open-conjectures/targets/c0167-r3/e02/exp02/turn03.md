```python
from itertools import combinations
from math import isqrt
import sympy as S

k, j, h, e, y = S.symbols("k j h e y")
q = k-h
P = y*((k+y)*(k+y-1+e)-q)-(k-j)**2
print("Near-private P(1):", S.factor(P.subs(y,1)))
print("P'(y)-k^2:", S.collect(S.expand(S.diff(P,y)-k*k), k))

# Sparse s<k: after bounding the auxiliary loss, the remaining gap
# is >= s*(k-s)*(1/k^2 - (1/sqrt(k-1)-1/sqrt(k))^2).
# Bound (sqrt(k)+sqrt(k-1))^2 strictly below by 4*(k-1).
sparse = (k-1)/k**2 - 1/(4*k*(k-1))
print("Sparse cutoff slack:", S.factor(sparse-1/(k+2)))
print("s=k nonbridge cutoff slack:", S.factor(1/k-1/(k+1)**2-1/(k+2)))

# Bridge: v solves v*(k+2-v)=1, and its degree loss L satisfies
# 1/[4*(k+1)^2] < L < 1/(k+1)^2. Then
# v-1/(k+2)=v^2/(k+2) < 1/[(k+1)^2*(k+2)].
print("Bridge lower gap bound:", S.factor(1/(k+2)-1/(k+1)**2))
print("Bridge upper cutoff slack bound:",
      S.factor(1/(4*(k+1)**2)-1/((k+1)**2*(k+2))))

# Directly certify the exceptions to the k>=4 sparse estimate.
scale = 10**20
for K in (1,2,3):
    nonbridges, bridges = [], []
    for a in range(K+1):
        for b in range(a+1):
            for edge in (0,1):
                if a+b == 0 or (not b and not edge):
                    continue
                U,V = 2*K,2*K+1
                edges = []
                for off,first,last in ((0,U,V),(K,V,U)):
                    edges.extend(combinations(range(off,off+K),2))
                    edges.extend((off+i,first) for i in range(a))
                    edges.extend((off+i,last) for i in range(K-b,K))
                if edge:
                    edges.append((U,V))
                M = S.zeros(2*K+2)
                for i,l in edges:
                    M[i,l] = M[l,i] = 1
                deg = list(map(int,M*S.ones(M.rows,1)))
                lo = hi = 0
                for i,l in edges:
                    w = deg[i]*deg[l]
                    z = isqrt(scale**2//w)
                    lo += z
                    hi += z + int(w*z*z != scale**2)
                intervals = M.charpoly().as_poly().intervals(eps=S.Rational(1,scale))
                roots = [iv for iv,mul in intervals for _ in range(mul)]
                ll, lh = roots[-2]
                gap = (S.Rational(lo,scale)-1-lh, S.Rational(hi,scale)-1-ll)
                record = (*gap, (a,b,edge))
                (bridges if (a,b,edge)==(K,0,1) else nonbridges).append(record)
    cap = S.Rational(1,K+2)
    assert len(bridges)==1 and 0<bridges[0][0]<=bridges[0][1]<cap
    assert min(z[0] for z in nonbridges)>cap
    L = min(z[0] for z in nonbridges)
    H = min(z[1] for z in nonbridges)
    print("k, nonbridges, 10^9 * smallest nonbridge gap, minimizer(s):",
          K,len(nonbridges),(S.floor(10**9*L),S.ceiling(10**9*H)),
          [z[2] for z in nonbridges if z[0]<=H])
```
