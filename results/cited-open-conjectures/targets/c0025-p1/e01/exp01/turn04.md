```python
from fractions import Fraction
from itertools import combinations

I = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
F = ((0,0,0,2), (0,0,2,0), (0,1,0,0), (1,0,0,0))
C = ((2,-1,0,0), (-1,2,-1,0), (0,-2,2,-1), (0,0,-1,2))
S = [tuple(tuple(I[i][j] - (C[a][i] if j == a else 0)
                 for j in range(4)) for i in range(4)) for a in range(4)]

def mul(A, B):
    cols = tuple(zip(*B))
    return tuple(tuple(a*x+b*y+c*z+d*t for x,y,z,t in cols) for a,b,c,d in A)

def closure(seeds, neighbors):
    seen = set(seeds)
    queue = list(seen)
    for x in queue:
        for y in neighbors(x):
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen

coset = closure([F], lambda M: (mul(s,M) for s in S))
assert len(coset) == 1152
classes = []
while coset:
    M = min(coset)
    orb = closure([M], lambda N: (mul(mul(s,N),s) for s in S))
    assert orb <= coset
    coset -= orb
    classes.append((M,len(orb)))

def det(A):
    if not A:
        return 1
    return sum((-1)**j*v*det(tuple(r[:j]+r[j+1:] for r in A[1:]))
               for j,v in enumerate(A[0]) if v)

def order_polynomial(M):
    p = tuple((-1)**j * sum(det(tuple(tuple(M[u][v] for v in J) for u in J))
                             for J in combinations(range(4),j)) for j in range(5))
    return p if sum(a*2**i for i,a in enumerate(p)) > 0 else tuple(-a for a in p)

def kernel_test(M,k,L,x):
    return all((k*(a*x[0]+b*x[1]+c*x[2]+d*x[3])-xi) % L == 0
               for (a,b,c,d),xi in zip(M,x))

# Independent q=8 check: explicitly saturate the two Levi torus kernels
# under simple reflections, without using a canonical Weyl-orbit key.
k, q, L = 2, 8, 63
split = {tuple((q+1)*v % L for v in (a,b,k*b,k*a))
         for a in range(q-1) for b in range(q-1)}
nonsplit = {tuple(v % L for v in ((q-1)*b,b,k*b,k*(q-1)*b)) for b in range(L)}
for X,M in ((split,F),(nonsplit,mul(S[0],F))):
    A = tuple(tuple(k*a-i for a,i in zip(r,s)) for r,s in zip(M,I))
    assert len(X) == abs(det(A)) and all(kernel_test(M,k,L,x) for x in X)
U = closure(split | nonsplit,
            lambda x: (tuple((v-x[i]*b) % L for v,b in zip(x,C[i])) for i in range(4)))

rows, weights = [], {}
for M,c in classes:
    p = order_polynomial(M)
    weights[p] = weights.get(p,0)+c
    n = sum(a*k**i for i,a in enumerate(p))
    h = sum(kernel_test(M,k,L,x) for x in U)
    rows.append((n,h,c))
delta = sum(Fraction(c*(n-h),1152*n) for n,h,c in rows)
assert delta == Fraction(200343287,323749075)
print("q=8 degree:", (q**6+1)*(q**2+1)*(q**3+1),
      "|U|:",len(U),"delta:",delta)
print("Independent (torus order, hits, Weyl multiplicity):", sorted(rows))

# For every q=2*k^2, r=2*k, these polynomials give the torus orders
# (q-1)(q-r+1), (q-1)(q+r+1), q^2+1, respectively.
ps = ((-1,2,0,-4,4), (-1,-2,0,4,4), (1,0,0,0,4))
cs = tuple(weights[p] for p in ps)
assert cs == (144,144,72)
print("Symbolic order polynomials (constant coefficient first) and multiplicities:",
      list(zip(ps,cs)))

# (q-r+1)(q+r+1)=q^2+1 is coprime to the Levi exponent L=q^2-1.
# Hence the three hit counts are at most q-1, q-1, 1, respectively.
# The factors q-r+1, q+r+1, q^2+1 are increasing for k>=2.
bound = sum(Fraction(c,1152)*(1-Fraction(1,d)) for c,d in zip(cs,(5,13,65)))
print("All q>=8: delta >=",bound,"; excess over 89/325 >=",bound-Fraction(89,325))
```
