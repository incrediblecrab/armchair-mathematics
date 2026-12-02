```python
from math import comb, factorial, sumprod
from fractions import Fraction

def gamma_samples(p, q):
    s = p + q
    m = s // 2
    X = [comb(n+p-1, p-1) for n in range(p*m+1)]
    # At c=q,q+1 use polynomial continuation, not a geometric assertion.
    def y(n):
        a = n+q
        return comb(a,q) if a >= 0 else (-1)**q * comb(q-a-1,q)
    Y = [y(n) for n in range(-m, (q+(q+1)*(p-1))*m+1)]
    slices = [[(X[(k+(p-1)*j)::-1], k+(q-1)*j+m, j)
               for j in range(k+1)] for k in range(m+1)]
    W = [(-1)**a * comb(s+2,a) for a in range(m+1)]
    T = [[comb(s-2*a,i-a) for a in range(i)] for i in range(m+1)]
    rows = []
    for c in range(1,q+2):
        L = [sum(sumprod(x,Y[b-c*j:b-c*j+c*len(x):c]) for x,b,j in layer)
             for layer in slices]
        g = []
        for i in range(m+1):
            g.append(sumprod(W[:i+1],L[i::-1])-sumprod(T[i],g))
        rows.append(g)
    return rows

def falling_matrix(q):
    f = [1]
    M = []
    for r in range(q+1):
        M.append([v*(factorial(q)//factorial(r)) for v in f])
        f = [a-r*b for a,b in zip([0]+f,f+[0])]
    return M

polys = entries = negatives = zeros = neg_newton = 0
first_bad = []
negative_orders = {}
for s in range(4,37):
    for p in range(2,s-1):
        q = s-p
        rows = gamma_samples(p,q)
        M = falling_matrix(q)
        for i, col in enumerate(zip(*rows)):
            if not i:
                continue
            delta = list(col)
            a = [0]*(q+1)  # q! * [u^j] gamma_i(1+u)
            for row in M:
                neg_newton += delta[0] < 0
                for j,v in enumerate(row):
                    a[j] += v*delta[0]
                delta = [y-x for x,y in zip(delta,delta[1:])]
            scale = factorial(q)
            for u,actual in enumerate(col):
                assert sum(v*u**j for j,v in enumerate(a)) == scale*actual
            polys += 1
            entries += len(a)
            for j,v in enumerate(a):
                zeros += v == 0
                if v < 0:
                    negatives += 1
                    negative_orders[j] = negative_orders.get(j,0)+1
                    if len(first_bad)<5:
                        first_bad.append((p,q,i,j,str(Fraction(v,scale))))
            if (p,q)==(2,3):
                print("p=2 q=3 gamma index",i,"powers of c-1:",
                      [str(Fraction(v,scale)) for v in a])
    if s in (20,30,36):
        print("through p+q",s,"polynomials",polys,"Taylor entries",entries,
              "negative",negatives,"zero",zeros,"negative Newton entries",neg_newton,
              flush=True)
print("negative Taylor orders and counts",negative_orders,"first examples",first_bad)
```
