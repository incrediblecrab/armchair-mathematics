```python
from itertools import product
from collections import Counter
from math import prod

# Rank 6: H*(x) = (1+x)^5 A + x(1+x)^3 B + x^2(1+x) C.
# Compute each flag number's contribution to (A,B,C) in two ways.
def mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    return v

transform = {}
for T in range(32):
    g = [0,0,0]
    for S in range(16):
        if S & (S << 1) or S & T:
            continue
        g[S.bit_count()] += (-1)**(5-S.bit_count()-T.bit_count())

    # Directly from the incidence inverse: put Z=(zeta^rev)^sgn.
    # (Z H*^{-1})_st = (-1)^d (1+x+...+x^d), and H*=(Z H*^{-1})^{-1} Z.
    # Group its inverse-chain expansion by the proper ranks T.
    ranks = [0]+[i+1 for i in range(5) if T & (1<<i)]
    h = [(-1)**(7+T.bit_count())]*(6-ranks[-1])
    for a,b in zip(ranks,ranks[1:]):
        h = mul(h,[1]*(b-a+1))
    A,B,C = g
    assert h == [A,5*A+B,10*A+3*B+C,10*A+3*B+C,5*A+B,A]
    transform[T] = g

# Count ordered component-rank arrays. A row is weighted by its visits
# to ranks 1 and 2, encoded as a two-bit mask.
G = [Counter() for _ in range(3)]
states = [v for v in product(range(4),repeat=3) if sum(v)<=5]
up = {v:[w for w in states if w!=v and all(a<=b for a,b in zip(v,w))]
      for v in states}
def walk(v,T,masks):
    for i,n in enumerate(transform[T]):
        G[i][masks] += n
    for w in up[v]:
        m = tuple(s | (1 if b==1 else 2 if b==2 else 0)
                  for s,b in zip(masks,w))
        walk(w,T | (1 << (sum(w)-1)),m)
walk((0,0,0),0,(0,0,0))

def contract(rows):
    a,b,c = rows
    return tuple(sum(n*a[i]*b[j]*c[k] for (i,j,k),n in g.items())
                 for g in G)
def weights(p,q):
    c = p*(p-1)*q*q//2
    return (1,p*q,p+c,p*q+2*c)
def gamma(P):
    return contract([weights(*pair) for pair in P])
def delta(v):
    a,b,c = v
    return b*b-4*a*c

examples = [((2,3),(3,5),(7,4)), ((2,101),(17,3),(5,23)),
            ((2,3),(2,3),(2,3))]
for P in examples:
    v = gamma(P)
    print("branches, gamma, discriminant:",P,v,delta(v))

# Exact full-orthant test after p=2+u, q=3+v. W[i,j] gives the
# coefficient of u^i v^j in twice each of the four row weights.
W = {}
for i,j in product(range(3),repeat=2):
    p = (2,1,0)[i]
    a = 2*p*(3,1,0)[j]
    d = (2,3,1)[i]*(9,6,1)[j]
    W[i,j] = (2*int(i==j==0),a,2*p*int(j==0)+d,a+2*d)

# Six base-5 digits encode exponents; no carries in the discriminant.
F = {}
for e in product(range(3),repeat=6):
    v = contract([W[e[k],e[k+1]] for k in (0,2,4)])
    if any(v):
        F[sum(z*5**i for i,z in enumerate(e))] = v
for P in examples:
    X = [n-m for pair in P for n,m in zip(pair,(2,3))]
    value = [0]*3
    for k,v in F.items():
        t = prod(x**((k//5**i)%5) for i,x in enumerate(X))
        for j in range(3):
            value[j] += t*v[j]
    assert tuple(value) == tuple(8*n for n in gamma(P))

print("8*gamma support union, constant:",len(F),F[0])
print("gamma coefficient minima including zeros:",
      tuple(min(0,min(v[i] for v in F.values())) for i in range(3)))
seps = [k for k in range(1,101)
        if all(k*b-k*k*a-c>=0 for a,b,c in F.values())
        and k*F[0][1]-k*k*F[0][0]-F[0][2]>0]
print("integer k with coefficient certificate for gamma(-1/k)<0:",seps)
if seps:
    k = seps[0]
    Q = {i:k*b-k*k*a-c for i,(a,b,c) in F.items()}
    print("k, constant, #positive, least positive:",k,Q[0],
          sum(z>0 for z in Q.values()),min(z for z in Q.values() if z>0))

D = Counter()
for i,(a,b,c) in F.items():
    for j,(aa,bb,cc) in F.items():
        D[i+j] += b*bb-4*a*cc
print("64*discriminant: constant, #negative, #positive, minimum nonzero, maximum:",
      D[0],sum(z<0 for z in D.values()),sum(z>0 for z in D.values()),
      min(z for z in D.values() if z),max(D.values()))
```
