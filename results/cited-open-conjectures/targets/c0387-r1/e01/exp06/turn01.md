```python
from math import comb
from operator import mul

def data(p, q, c):
    s = p + q
    d = s + 1
    X = [comb(n+p-1, p-1) for n in range(p*d+1)]
    Y = [comb(n+q, q) for n in range((q-c+c*p)*d+1)]
    L = []
    for k in range(d+1):
        total = 0
        for j in range(k+1):
            A, B = k+(p-1)*j, k+(q-c-1)*j
            total += sum(map(mul, X[A::-1], Y[B:B+c*A+1:c]))
        L.append(total)
    h = [sum((-1)**a * comb(d+1, a) * L[i-a] for a in range(i+1))
         for i in range(d+1)]
    assert h[d] == 0 and h[:s+1] == h[:s+1][::-1], (p,q,c,h)
    g = []
    for i in range(s//2+1):
        g.append(h[i] - sum(v*comb(s-2*a,i-a) for a,v in enumerate(g)))
    assert all(h[i] == sum(g[a]*comb(s-2*a,i-a)
                           for a in range(min(i,s-i)+1))
               for i in range(s+1))
    return L,h,g

triples = coeffs = adjacent = decreases = ties = interior_min = 0
smallest = None
first_dip = None
for s in range(4,31):
    for p in range(2,s-1):
        q = s-p
        rows = []
        for c in range(1,q):
            L,h,g = data(p,q,c)
            triples += 1
            coeffs += len(g)-1
            if (p,q,c) == (2,2,1):
                print("baseline L,h,g:", L,h,g, flush=True)
            for i,v in enumerate(g[1:],1):
                rec = (v,p,q,c,i)
                if smallest is None or rec < smallest:
                    smallest = rec
                if v <= 0:
                    print("NONPOSITIVE", rec, "L,h,g:",L,h,g, flush=True)
                    if v < 0:
                        raise SystemExit
            rows.append(g)
        for i,col in enumerate(zip(*rows)):
            if not i:
                continue
            adjacent += len(col)-1
            decreases += sum(b<a for a,b in zip(col,col[1:]))
            ties += sum(b==a for a,b in zip(col,col[1:]))
            if len(col)>=3 and min(col)<min(col[0],col[-1]):
                interior_min += 1
                if first_dip is None:
                    first_dip = (p,q,i,col)
            if (p,q)==(3,5):
                print("p=3 q=5 index",i,"values in coupling order",col)
    if s in (12,20,26,30):
        print("through p+q =",s,"triples",triples,
              "nonconstant gamma coefficients",coeffs,"minimum",smallest,flush=True)
print("adjacent comparisons, decreases, ties, strict interior minima, first dip:",
      adjacent,decreases,ties,interior_min,first_dip)
```
