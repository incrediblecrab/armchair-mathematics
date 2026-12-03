```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb
import sympy as sp

q = sp.symbols("q")

# Coefficients of B^m, B=(1+q)^2/q, predicted by Lagrange inversion
# of Y = B*z*(1+Y)*(Y+z)/(1-z)^2, Y=sum_{r>=1} single(r)*z^r.
def closed(r, m):
    if m == 0:
        return int(r == 0)
    return sum((comb(m, i)*comb(m, i+1)//m)*comb(r+m-2-i, 2*m-1)
               for i in range(min(m-1, r-m-1)+1))

# Check the closed form against the deletion recurrence in Z[B].
P = [{0: 1}]
for r in range(1, 41):
    v = Counter()
    for s in range(r):
        for t in range(r-s):
            w = r-1-s-t + int(s > 0)
            if w:
                for i, a in P[s].items():
                    for j, b in P[t].items():
                        v[1+i+j] += w*a*b
    assert dict(v) == {m: closed(r,m) for m in range(1,r)}
    P.append(v)
print("Closed form agrees coefficientwise in B through r=40.")

# Independent check starting directly from the paper's filling formula
# (2.3), then applying (1.4) by power-sum plethysm.
def partitions(n, top):
    if not n:
        yield ()
    for i in range(min(n, top), 0, -1):
        for tail in partitions(n-i, i):
            yield (i,)+tail

@cache
def pm(alpha, caps):
    # Coefficient of x^caps in p_alpha.
    if not alpha:
        return int(not any(caps))
    a = alpha[0]
    return sum(pm(alpha[1:], caps[:j]+(v-a,)+caps[j+1:])
               for j,v in enumerate(caps) if v >= a)

def direct(r):
    n, N = r*(r+1)//2, r+1
    A = comb(r+1, 3)
    parts = list(partitions(n, n))
    cells = [(i,j) for i in range(r) for j in range(r-i)]
    index = {c:a for a,c in enumerate(cells)}
    triples, descents = [], []
    for a,(i,j) in enumerate(cells):
        south = index[i-1,j] if i else n
        if i:
            descents.append((a,south,r-i-j))
        for k in range(j+1,r-i):
            triples.append((a,index[i,k],south))
    Hm = []
    for beta in parts:
        letters = tuple(i for i,v in enumerate(beta) for _ in range(v))
        hist = Counter()
        for w0 in set(permutations(letters)):
            w = w0+(n,)  # infinity below the bottom row
            maj = sum(L for a,b,L in descents if w[a] > w[b])
            # (u,v,South(u)) is clockwise and in reading order. Thus an
            # odd number of strict inversions gives an inversion triple.
            inv = sum(((w[a]>w[b])+(w[a]>w[c])+(w[b]>w[c])) % 2
                      for a,b,c in triples)
            hist[maj+inv] += 1
        Hm.append(sum(v*q**d for d,v in hist.items()))
    T = sp.Matrix([[pm(alpha,beta) for alpha in parts] for beta in parts])
    Hp = T.inv()*sp.Matrix(Hm)
    pleth = [v*sp.prod(q**a-1 for a in alpha) for v,alpha in zip(Hp,parts)]
    delta = tuple(range(N-1,-1,-1))
    for mask in range(1<<r):
        p = [0]+[(mask>>i)&1 for i in range(r)]+[0]
        lam = tuple(r-i+p[i]-p[i+1] for i in range(N))
        if any(a<b for a,b in zip(lam,lam[1:])):
            continue
        # The Weyl alternant extracts [s_lam]p_alpha.
        chi = [0]*len(parts)
        for perm in permutations(range(N)):
            caps = tuple(lam[i]+delta[i]-delta[perm[i]] for i in range(N))
            if min(caps)<0:
                continue
            sign = (-1)**sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
            beta = tuple(sorted((v for v in caps if v),reverse=True))
            for j,alpha in enumerate(parts):
                chi[j] += sign*pm(alpha,beta)
        exact = sp.cancel(sum(c*v for c,v in zip(chi,pleth))/(q-1)**n)
        expected = q**A
        for run in format(mask, f"0{r}b").split("0"):
            if run:
                expected *= sum(a*((q+1)**2/q)**m for m,a in P[len(run)].items())
        assert sp.cancel(exact-expected)==0, (r,lam,exact)
        if mask == (1<<r)-1:
            print("Direct (2.3),(1.4):", r, lam, sp.factor(exact))

for r in (2,3):
    direct(r)

for r in (25,50,100):
    C = [closed(r,m) for m in range(r)]
    A = comb(r+1,3)
    center = sum(v*comb(2*m,m) for m,v in enumerate(C))
    total = sum(v*4**m for m,v in enumerate(C))
    assert C[-1] == 1 and all(v>0 for v in C[1:])
    print("r, support, center, sum:",r,(A-r+1,A+r-1),center,total)
```
