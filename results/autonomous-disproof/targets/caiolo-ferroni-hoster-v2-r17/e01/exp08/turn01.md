```python
from math import comb
from sympy import factorint

def rank(F):
    d, a, b = F
    return d + a + 2*b

types = sorted(((d,a,b) for d in range(3) for a in range(7) for b in range(4)
                if a+b and d+a+2*b <= 6), key=rank)

# Theorem 4.9: W[T][j] is the coefficient of flag number alpha(T) in gamma_j.
W = [[0]*4 for _ in range(64)]
for S in range(32):
    if S & (S << 1):
        continue
    D = 63 ^ S
    T = D
    while True:
        W[T][S.bit_count()] += (-1)**(D.bit_count()-T.bit_count())
        if not T:
            break
        T = (T-1) & D

def subcount(q, F, G):
    d,a,b = F
    e,c,h = G
    if e > d or h > b:
        return 0
    page = sum(comb(a,j)*comb(b-h,c-j)*(q+1)**(c-j)
               for j in range(max(0,c-b+h), min(a,c)+1))
    gauss = q+1 if (d,e) == (2,1) else 1
    return gauss * q**((d-e)*(c+2*h)) * comb(b,h) * page

def page_weights(q):
    flags = {}
    weights = {}
    for F in types:
        r = rank(F)
        bit = 1 << (r-1)
        f = [1] + [0]*(bit-1)
        for G, lower in flags.items():
            s = rank(G)
            if s >= r:
                continue
            n = subcount(q,F,G)
            if n:
                offset = 1 << (s-1)
                for mask,v in enumerate(lower):
                    f[offset+mask] += n*v
        flags[F] = f
        weights[F] = [sum(v*W[bit+mask][j] for mask,v in enumerate(f))
                      for j in range(4)]
    return weights

def gamma(q,m,weights):
    g = W[0].copy()
    for F, v in weights.items():
        n = subcount(q,(2,0,m),F)
        for j in range(4):
            g[j] += n*v[j]
    return tuple(g)

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def chow(g):
    return [sum(g[j]*comb(6-2*j,k-j) for j in range(4) if j <= k <= 6-j)
            for k in range(7)]

def differences(v):
    v = list(v)
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

# Along one descending flag, at most six active pages ever contribute q+1.
# The D-Gaussians contribute degree <=1 in total, and the lift exponents
# sum to <=2*6. Thus deg_q gamma <=19. Only the first descent involves m.
Q = list(range(2,82))
M = list(range(3,37))
grid = []
candidate = None
for q in Q:
    weights = page_weights(q)
    row = []
    for m in M:
        g = gamma(q,m,weights)
        delta = disc(g)
        row.append((*g,delta))
        if (len(factorint(q)) == 1 and candidate is None and
            ((g[3] and delta < 0) or
             (not g[3] and g[2] and g[1]**2 < 4*g[0]*g[2]))):
            candidate = (q,m,g,chow(g),delta)
    grid.append(row)

for q,m in [(2,3),(2,6),(3,3),(4,10)]:
    *g,delta = grid[q-2][m-3]
    print("q,m =",q,m,"gamma =",g,"H ascending =",chow(g),"disc =",delta)
print("counterexample in evaluated grid:",candidate)

# Binomial-basis certificates for all integer q,m, not a floating-point scan:
# coefficients of binom(q-2,i)*binom(m-3,j) are mixed forward differences.
for k,name in enumerate(("gamma0","gamma1","gamma2","gamma3","discriminant")):
    dm = 6 if k < 4 else 24
    dq = 19 if k < 4 else 76
    rows = [differences(z[k] for z in row) for row in grid]
    assert all(not any(row[dm+1:]) for row in rows)
    columns = [differences(row[j] for row in rows) for j in range(dm+1)]
    assert all(not any(col[dq+1:]) for col in columns)
    coeff = {(i,j):v for j,col in enumerate(columns)
             for i,v in enumerate(col) if v}
    neg = [(i,j) for (i,j),v in coeff.items() if v < 0]
    print(name, "bidegree(q,m) =", (max(i for i,j in coeff),max(j for i,j in coeff)),
          "nonzero coefficients =",len(coeff),"negative =",len(neg),
          "first negative indices =",neg[:12],"constant =",columns[0][0])
    if neg:
        badq = [q for q,row in zip(Q,rows)
                if len(factorint(q)) == 1 and min(row[:dm+1]) < 0]
        print("field sizes not certified for every m by univariate differences:",badq)
```
