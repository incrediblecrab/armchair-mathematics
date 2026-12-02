```python
from math import comb, factorial, sumprod
from fractions import Fraction
from functools import lru_cache
from time import monotonic

def gamma_rows(p, q):
    s = p + q
    m = s // 2
    X = [comb(n+p-1, p-1) for n in range(p*m+1)]
    # Extend binom(n+q,q) polynomially only for interpolation samples.
    Y = [comb(n+q,q) if n+q >= 0 else (-1)**q*comb(-n-1,q)
         for n in range(-m,0)] + [1]
    for n in range(1,(q+(q+1)*(p-1))*m+1):
        Y.append(Y[-1]*(n+q)//n)
    layers = [[(X[k+(p-1)*j::-1], m+k+(q-1)*j, j)
               for j in range(k+1)] for k in range(m+1)]
    W = [(-1)**a*comb(s+2,a) for a in range(m+1)]
    T = [[comb(s-2*a,i-a) for a in range(i)] for i in range(m+1)]
    rows = []
    for c in range(1,q+2):
        L = [sum(sumprod(x,Y[b-c*j:b-c*j+c*len(x):c]) for x,b,j in layer)
             for layer in layers]
        g = []
        for i in range(m+1):
            g.append(sumprod(W[:i+1],L[i::-1])-sumprod(T[i],g))
        rows.append(g)
    return rows

@lru_cache(None)
def transform(n,w):
    # For F of degree <= n compute n! (1+t)^n F(1+w*t/(1+t)).
    # Row r multiplies the r-th forward difference of F at 1.
    rows = []
    prod = [1]
    for r in range(n+1):
        row = [0]*(n+1)
        for j,a in enumerate(prod):
            for k in range(n-r+1):
                row[j+k] += a*comb(n-r,k)
        rows.append([a*(factorial(n)//factorial(r)) for a in row])
        prod = [(w-r)*a-r*b for a,b in zip([0]+prod,prod+[0])]
    return tuple(zip(*rows))

def bern(values,w):
    n = len(values)-1
    diff = []
    v = list(values)
    while v:
        diff.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    b = [sumprod(col,diff) for col in transform(n,w)]
    scale = factorial(n)
    assert b[0] == scale*values[0] and b[-1] == scale*values[w]
    if w >= 2:
        assert sum(a*(w-1)**(n-j) for j,a in enumerate(b)) == scale*w**n*values[1]
    return b

start = monotonic()
polys = [0,0]
entries = [0,0]
nonpos = [0,0]
mins = [None,None]
first = [None,None]
triples = integer_entries = 0
for s in range(4,49):
    for p in range(2,s-1):
        q = s-p
        rows = gamma_rows(p,q)
        triples += q-1
        integer_entries += (q-1)*(s//2)
        for i,vals in enumerate(zip(*rows)):
            if not i:
                continue
            tests = [(vals,q-2)]
            if q >= 3:
                tests.append(([b-a for a,b in zip(vals,vals[1:])],q-3))
            for mode,(v,w) in enumerate(tests):
                # mode 0: F(c)=gamma_i(c), c in [1,q-1].
                # mode 1: F(c)=gamma_i(c+1)-gamma_i(c), c in [1,q-2].
                b = bern(v,w)
                n = len(v)-1
                polys[mode] += 1
                entries[mode] += n+1
                for j,a in enumerate(b):
                    den = factorial(n)*comb(n,j)
                    if a <= 0:
                        nonpos[mode] += 1
                        if first[mode] is None:
                            first[mode] = (p,q,i,j,str(Fraction(a,den)))
                    rec = mins[mode]
                    if rec is None or a*rec[0].denominator < rec[0].numerator*den:
                        mins[mode] = (Fraction(a,den),p,q,i,j)
                if (p,q,i)==(2,4,2):
                    print("p=2 q=4 i=2 mode",mode,"admissible integer values",v[:w+1],
                          "Bernstein coefficients",
                          [str(Fraction(a,factorial(n)*comb(n,j))) for j,a in enumerate(b)])
            if min(vals[:q-1]) < 0:
                print("NEGATIVE gamma",p,q,i,vals[:q-1],flush=True)
                raise SystemExit
    if s in (30,36,40,44,48) or monotonic()-start > 215:
        print("through p+q",s,"admissible triples",triples,"integer entries",integer_entries,
              "polynomials",polys,"Bernstein entries",entries,"nonpositive",nonpos,
              "minima",mins,"first nonpositive",first,flush=True)
    if monotonic()-start > 215:
        break
```
