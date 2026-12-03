```python
from itertools import permutations
from math import comb
from collections import Counter
import sympy as S
from sympy.polys.rings import ring

R, q, t = ring("q,t", S.ZZ)
lam = (4, 3, 1, 0)
delta = (3, 2, 1, 0)
targets = [(3, 3, 1, 1), (3, 2, 2, 1), (2, 2, 2, 2)]

def parts(n, bound, slots):
    if not slots:
        if not n:
            yield ()
        return
    for v in range(min(n, bound), -1, -1):
        for p in parts(n-v, v, slots-1):
            yield (v,) + p

def weight(beta, p):
    return sum((q**v*t**u for v, u in zip(beta, p)), R.zero)

alt = [(p, (-1)**sum(p[i] < p[j] for i in range(4) for j in range(i+1, 4)))
       for p in permutations(delta)]
E = weight(lam, delta)
c = R.one
for i, row in enumerate(lam):
    for j in range(1, row+1):
        c *= 1-q**(row-j)*t**(1+sum(v >= j for v in lam[i+1:]))
J = {lam: c}
for nu in parts(8, 8, 4):
    if nu >= lam:
        continue
    off = R.zero
    for p, sign in alt:
        beta = tuple(n+d-u for n,d,u in zip(nu, delta, p))
        if min(beta) >= 0:
            shape = tuple(sorted(beta, reverse=True))
            if shape in J:
                off += sign*(weight(beta,p)-E)*J[shape]
    J[nu] = off.exquo(E-weight(nu,delta))

def hall_entry(mu):
    H = {mu: R.one}
    for j in (3, 2, 1):
        for i in range(j):
            out = {}
            for beta, w in H.items():
                for r in range(beta[j]+1):
                    b = list(beta)
                    b[i] += r
                    b[j] -= r
                    b = tuple(b)
                    u = (t-1)*t**(r-1) if r else R.one
                    out[b] = out.get(b,R.zero) + w*u
            H = out
    return sum((w*J.get(tuple(sorted(b,reverse=True)),R.zero)
                for b,w in H.items()), R.zero)

for mu in targets:
    F = hall_entry(mu)
    G = F.exquo((1-t)**4)
    T = [(i,j,int(w)) for (i,j),w in G.items()]
    D = max(j for i,j in F)
    A = max(i for i,j in F)
    K = D+1
    # These moments make the coefficient vanish once all terms are active,
    # for every k, not just for the finite specializations checked below.
    assert all(sum(w*i**r*j**s for i,j,w in T) == 0
               for r in range(4) for s in range(4-r))

    def C(k,d):
        return sum(w*comb(d-i*k-j+3,3) for i,j,w in T if d >= i*k+j)

    print("\nmu",mu,"D",D)
    finite_neg = finite_holes = 0
    for k in range(1,K):
        vals = [C(k,d) for d in range(1+max(i*k+j for i,j,w in T))]
        support = [d for d,v in enumerate(vals) if v]
        finite_neg += sum(v<0 for v in vals)
        finite_holes += support[-1]-support[0]+1-len(support)
    print("k=1..D: negatives",finite_neg,"interior zeros",finite_holes)

    # Independent boundary sign certificate in the Newton basis in k-K.
    boundary = Counter()
    for a in range(A+1):
        for h in range(-1,D+1):
            row = [C(K+z,a*(K+z)+h) for z in range(4)]
            ds = []
            while row:
                ds.append(row[0])
                row = [v-u for u,v in zip(row,row[1:])]
            tag = ("zero" if not any(ds) else "strictly positive"
                   if ds[0]>0 and min(ds)>=0 else "other")
            boundary[tag] += 1
            if tag == "other":
                print("boundary requiring roots",a,h,ds)
    print("boundary Newton certificates",dict(boundary))

    # Remaining degrees between adjacent boundaries have h=D+1+u,
    # k=D+3+u+v. Here u,v run independently over all nonnegative integers.
    # Exactly the layers i<=a contribute, so total degree in (u,v) is <=3.
    # Certify in the basis binom(u,r)*binom(v,s) by forward differences.
    print("gap rows: a, base value, minima of differences of orders 1,2,3")
    for a in range(A+1):
        V = {}
        for u in range(4):
            for v in range(4-u):
                k = D+3+u+v
                d = a*k+D+1+u
                V[u,v] = C(k,d)
        B = {(r,s): sum((-1)**(r+s-u-v)*comb(r,u)*comb(s,v)*V[u,v]
                        for u in range(r+1) for v in range(s+1))
             for r in range(4) for s in range(4-r)}
        print(a,B[0,0],*(min(B[r,n-r] for r in range(n+1)) for n in (1,2,3)))
        if min(B.values()) < 0:
            print("signed gap Newton coefficients",sorted(B.items()))
```
