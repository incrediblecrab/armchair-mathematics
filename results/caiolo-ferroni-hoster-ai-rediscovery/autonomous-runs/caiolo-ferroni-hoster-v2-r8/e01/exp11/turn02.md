```python
from itertools import accumulate, product
from math import comb

R = [tuple(i+1 for i in range(6) if t >> i & 1) for t in range(64)]
def mask(v):
    return sum(1 << (r-1) for r in accumulate(i for i in v if i))
splits = []
for T in R:
    gaps = [b-a for a,b in zip((0,)+T, T)]
    splits.append([(mask(v), mask(b-a for a,b in zip(v,gaps)))
                   for v in product(*(range(d+1) for d in gaps))])

def mul(A,B):
    return tuple(sum(A[i]*B[j] for i,j in pairs) for pairs in splits)

def gamma(A):
    h = list(A)
    for i in range(6):
        b = 1 << i
        for t in range(64):
            if t & b:
                h[t] -= h[t ^ b]
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[63 ^ s]
    return tuple(g)

def uniform(d,n):
    def flag(T):
        a,w = 0,1
        for b in T:
            if b > d:
                return 0
            if b < d:
                w *= comb(n-a,b-a)
            a = b
        return w
    return tuple(map(flag,R))

def rank3(p,l,i):
    return tuple((1,p,l,i)[s & 3] if s < 8 else 0 for s in range(64))

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

# All operations are integer. Compute the mixed forward differences at the
# lower corner, i.e. coefficients in the shifted binomial-product basis.
def certificate(D, shape, corner):
    C = dict(D)
    for axis,n in enumerate(shape):
        for other in product(*(range(v) if j != axis else (0,)
                               for j,v in enumerate(shape))):
            ix = [other[:axis]+(i,)+other[axis+1:] for i in range(n)]
            row = [C[t] for t in ix]
            for t in ix:
                C[t] = row[0]
                row = [b-a for a,b in zip(row,row[1:])]
    neg = [(ix,c) for ix,c in C.items() if c < 0]
    print("corner",corner,"shape",shape,"grid min",min(D.values()),
          "Newton signs (-,0,+)",(len(neg),sum(c==0 for c in C.values()),
                                   sum(c>0 for c in C.values())),
          "least positive",min(c for c in C.values() if c>0),
          "first negative",next(iter(neg),None),flush=True)

assert gamma(uniform(7,7)) == (1,114,720,272)

D = {}
for i,q in enumerate(range(2,27)):
    p = q*q+q+1
    P = rank3(p,p,(q+1)*p)
    PP = mul(P,P)
    for j,n in enumerate(range(3,12)):
        g = gamma(mul(PP,rank3(2*n,n*n+2,2*n*n+2*n)))
        D[i,j] = disc(g)
        if i == j == 0:
            print("planes base gamma and discriminant",g,D[i,j],flush=True)
        if D[i,j] < 0:
            print("negative at formal (q,n)",q,n,g,D[i,j],flush=True)
certificate(D,(25,9),(2,3))

D = {}
unit = (1,)+(0,)*63
pairs = [mul(uniform(4,m),uniform(4,m)) for m in range(5,30)]
choose = [tuple(comb(k,h) for h in range(7)) for k in range(4,29)]
first_bad = None
for z,n in enumerate(range(3,28)):
    active = (0,)+uniform(2,n)[1:]
    powers = [unit]
    for h in range(6):
        powers.append(mul(powers[-1],active))
    for y,P in enumerate(pairs):
        rows = list(zip(*(gamma(mul(P,Q)) for Q in powers)))
        for x,C in enumerate(choose):
            g = tuple(sum(a*b for a,b in zip(row,C)) for row in rows)
            D[x,y,z] = disc(g)
            if x == y == z == 0:
                print("uniform blocks base gamma and discriminant",g,D[x,y,z],flush=True)
            if D[x,y,z] <= 0 and first_bad is None:
                first_bad = (x+4,y+5,n,g,D[x,y,z])
print("uniform blocks first nonpositive grid point",first_bad,flush=True)
certificate(D,(25,25,25),(4,5,3))
```
