```python
from collections import Counter
from itertools import product
from math import comb

def three_terms(a):
    h, n = 2*a, a+2
    lam = (a-1, 2, 1)
    A = sum(comb(r, 2) for r in lam)
    D = h*(a+4) + comb(a, 2) + 1 - n
    mid = D//2
    N = [[0]*(mid-A+1) for _ in range(3)]

    for t in product(range(3), range(3), range(2)):
        p = sum(t)
        nu = tuple(r-v for r, v in zip(lam, t))
        if p > 2 or not (nu[0] >= nu[1] >= nu[2] >= 0):
            continue
        # Encode q^shift * product_j (1-q^j)^E[j].
        E = Counter()
        def bracket(j):
            assert j > 0
            E[j] += 1
            E[1] -= 1

        shift = p*a-comb(p, 2) + sum(comb(r, 2) for r in nu)
        bracket(n-2*p)
        for j in range(1, a-p):
            bracket(j)
        for i in range(p):
            bracket(h-a+i)
            bracket(2-i)
        for i in range(2-p):
            bracket(h+i)

        # Principal hook-content for s_{nu'}(1,q,...,q^{h-1}).
        removed = []
        for i, r in enumerate(nu, 1):
            for j in range(1, r+1):
                hook = r-j+1 + sum(s >= j for s in nu[i:])
                E[h+i-j] += 1
                E[hook] -= 1
            removed.extend((i, j) for j in range(r+1, lam[i-1]+1))

        # s_{lambda'/nu'} on the same alphabet, including disconnected pairs.
        if p == 1:
            bracket(h)
        elif p == 2:
            (i,j), (k,l) = removed
            if i == k or j == l:
                vertical = (i == k)  # in the transposed skew shape
                shift += int(vertical)
                bracket(h)
                bracket(h-1 if vertical else h+1)
                E[2] -= 1
                E[1] += 1
            else:
                bracket(h)
                bracket(h)

        assert sum(E.values()) == 0
        assert 2*shift + sum(j*v for j,v in E.items()) == D
        m = mid-shift
        if m < 0:
            continue
        c = [1]+[0]*m
        for j,v in E.items():
            for _ in range(max(0, -v)):
                for d in range(j, m+1):
                    c[d] += c[d-j]
        for j,v in E.items():
            for _ in range(max(0, v)):
                for d in range(m, j-1, -1):
                    c[d] -= c[d-j]
        assert min(c) >= 0
        for d,x in enumerate(c, shift-A):
            N[p][d] += x
    return A,D,N

sizes = list(range(6,49)) + [56,64,80,96,128]
total = Counter()
nonunimodal = []
negative = None
for a in sizes:
    A,D,(u,v,w) = three_terms(a)
    f = [x-y+z for x,y,z in zip(u,v,w)]
    starts = [next(i for i,x in enumerate(row) if x) for row in (u,v,w)]
    assert starts == [0,2,5]
    assert (u[2],v[2],w[2]) == (comb(a+5,2),1,0)
    if any(x > y for x,y in zip(f,f[1:])):
        nonunimodal.append(a)
    total['zero'] += 2*A
    best = 0
    for i,x in enumerate(f):
        multiplicity = 1 if 2*(A+i)==D else 2
        total['positive' if x>0 else 'negative' if x<0 else 'zero'] += multiplicity
        if x < 0 and negative is None:
            negative = (a,2*a,(a-1,2,1),A+i,u[i],v[i],w[i],x)
        if x*u[best] < f[best]*u[i]:
            best = i
    if a in (6,8,16,32,48,64,96,128):
        print("a, support, tightest degree in lower half, floor(10^9*f/N0) there and at center:",
              a,(A,D-A), A+best,10**9*f[best]//u[best],10**9*f[-1]//u[-1])
    if a == 6:
        print("a=6 central degree and exact N0,N1,N2,f:",D//2,u[-1],v[-1],w[-1],f[-1])
print("sizes:",sizes)
print("full-grid counts:",dict(total),"nonunimodal:",nonunimodal,"first negative:",negative)
```
