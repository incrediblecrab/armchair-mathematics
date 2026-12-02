```python
from math import comb, prod
from collections import Counter

# Try to exclude the entire family at once. Relax C=q^c to any integer
# C=q+Z, and N=q^n to any integer N=q^6+Y, with Z,Y independently >=0.
# Use the multivariate Newton basis, nonnegative on this integer orthant.
W = [[0]*32 for _ in range(3)]
for S in range(16):
    if not (S & (S << 1)):
        U = 31 ^ S
        for T in range(32):
            if not (T & ~U):
                W[S.bit_count()][T] += (-1)**(U.bit_count()-T.bit_count())

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return out

def weights(q):
    Q = q**10 * prod(q**i-1 for i in range(1,6))
    w = {}
    for T in range(1,32):
        r = [i+1 for i in range(5) if T >> i & 1]
        a,k = r[0],r[-1]
        gaps = [v-u for u,v in zip([0]+r,r)]
        d = q**comb(k,2)*prod(q**i-1 for gap in gaps for i in range(1,gap+1))
        assert Q%d == 0
        v = w.setdefault((a,k),[0,0,0])
        for h in range(3):
            v[h] += W[h][T]*(Q//d)
    return Q,w

def evaluate(q,C,N,Q,w):
    K = Q*C**5
    g = [row[0]*K for row in W]
    for a in range(1,6):
        p = C**(5-a)*(C**a*prod(N-q**j for j in range(a)) -
                       prod(N-C*q**j for j in range(a)))
        for k in range(a,6):
            if k>a:
                p *= N-q**(k-1)
            for h,b in enumerate(w[a,k]):
                g[h] += b*p
    return g, g[1]**2-4*g[0]*g[2]

# Q/d is a polynomial: it is q^(10-binomial(k,2)) times the
# q-multinomial for the gaps, times prod_{i=k+1}^5(q^i-1).
# Therefore deg_q(Q/d)<=25. With N=q^6+Y and C=q+Z, each scaled
# gamma has deg_q<=25+5+6*5=60, deg_Z<=5, deg_Y<=5.
# One extra point on every axis checks the resulting degree bounds.
lines = {(z,y):[] for z in range(12) for y in range(12)}
base = None
for q in range(2,124):
    Q,w = weights(q)
    grid = []
    for z in range(12):
        row = []
        for y in range(12):
            g,d = evaluate(q,q+z,q**6+y,Q,w)
            row.append(d)
            if (q,z,y)==(2,0,0):
                K=Q*q**5
                base=([v//K for v in g],d//K**2,d)
        grid.append(newton(row))
    for y in range(12):
        for z,v in enumerate(newton([row[y] for row in grid])):
            lines[z,y].append(v)

counts = Counter()
neg = []
least = None
maxdeg = [0,0,0]
for (z,y),line in lines.items():
    for i,v in enumerate(newton(line)):
        if i>120 or z>10 or y>10:
            assert v==0
        elif v:
            counts["positive" if v>0 else "negative"] += 1
            if v<0:
                neg.append((i,z,y))
            elif least is None or v<least[0]:
                least=(v,(i,z,y))
            maxdeg=[max(a,b) for a,b in zip(maxdeg,(i,z,y))]
        else:
            counts["zero"]+=1
print("origin: gamma, D, scaled D =",base)
print("Newton coefficients in (q-2,C-q,N-q^6):",dict(counts))
print("actual axis degrees:",maxdeg,"least positive coefficient:",least)
print("negative index triples, if any:",neg[:30])
```
