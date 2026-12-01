```python
from math import comb, factorial, gcd
from functools import reduce
from sympy import ZZ
from sympy.polys.rings import ring

R, q, n = ring("q,n", ZZ)
one, zero = R.one, R.zero

# Independent calculation directly from the kernel inverse.
# Z_st=(-x)^d, S_st=(-1)^d, lambda=Z^{-1}S.
# H*=F Z where F^{-1}=(S-x Z)/(1-x).
G = {(0,0): one}
for a in range(1,8):
    for i in range(a+1):
        G[a,i] = G.get((a-1,i-1),zero) + q**i*G.get((a-1,i),zero)

F = {(0,0): [one]}
for rank in range(1,7):
    for a in range(rank+1):
        b = rank-a
        row = [zero]*(rank+1)
        for i in range(a+1):
            for j in range(b+1):
                d = rank-i-j
                if d == 0:
                    continue
                count = (-1)**(d+1)*G[a,i]*comb(b,j)
                for k, v in enumerate(F[i,j]):
                    term = count*v
                    for l in range(d+1):
                        row[k+l] += term
        F[a,b] = row

# Subtract the proper-flat part of F*F^{-1} from the proper-flat
# part of F*Z to cancel the unknown F_{bottom,top}.
fall = [one]
for j in range(6):
    fall.append(fall[-1]*(n-j))
B = [v*(720//factorial(j)) for j,v in enumerate(fall)]
H = [zero]*7                          # 720 H*, coefficient list in x
for (a,b), row in F.items():
    d = 7-a-b
    count = (-1)**(d+1)*G[7,a]*B[b]
    for k,v in enumerate(row):
        term = count*v
        for l in range(d):
            H[k+l] += term
assert H == H[::-1]

g = []
for k in range(4):
    g.append(H[k]-sum((g[i]*comb(6-2*i,k-i) for i in range(k)),zero))
e = [one]+[zero]*6
for k in range(1,7):
    for j in range(k,0,-1):
        e[j] += q**k*e[j-1]
assert g[0] == sum((B[j]*e[6-j] for j in range(7)),zero)

d,c,b,a = g
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
content = reduce(gcd, (int(v) for v in D.values()))
print("content of 720^4 Delta:",content)
def shifted_stats(P, s):
    # Coefficients in (q-s)^i n^j.
    T = {}
    for (k,j),v in P.items():
        for i in range(k+1):
            T[i,j] = T.get((i,j),0) + int(v)*comb(k,i)*s**(k-i)
    pos = sum(v>0 for v in T.values())
    neg = sum(v<0 for v in T.values())
    return (pos,neg,min(v for v in T.values() if v),T.get((0,0),0))
for s in (0,1,2):
    print("q shift",s,"gamma (positive count, negative count, min nonzero, constant):",
          [shifted_stats(P,s) for P in g])
    print("q shift",s,"discriminant, same stats:", shifted_stats(D,s))
def at(P,Q,N):
    return sum(int(v)*Q**i*N**j for (i,j),v in P.items())
for Q,N in [(2,0),(2,2),(3,3)]:
    gam = [at(P,Q,N)//720 for P in g]
    val, rem = divmod(at(D,Q,N),720**4)
    assert rem == 0
    print("(q,n)",(Q,N),"gamma",gam,"Delta",val)
print("discriminant degrees in q by increasing n exponent:",
      [max(i for i,k in D if k==j) for j in range(25)])
```
