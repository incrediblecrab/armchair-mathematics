```python
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb
from operator import mul
from time import monotonic

@cache
def geom(j):
    return tuple((-1)**k * comb(j-k,k) for k in range(j//2+1))

def gauss(n,t):
    g = [[1]]
    for a in range(1,n+1):
        p = g[-1]
        g.append([1]+[p[i-1]+t**i*p[i] for i in range(1,a)]+[1])
    return g

def gamma(n,q,s,bound=False):
    G,J = gauss(n,q),gauss(n,s)
    H = {}
    for a,b in product(range(n+1),repeat=2):
        d = a+b-2
        if d <= 0:
            continue
        v = [abs(c) if bound else (-1)**(d+1)*c for c in geom(d-1)]
        for l in range(1,d):
            tail = [0]*((d-l-1)//2+1)
            for i in range(max(0,l-b),min(a,l)+1):
                j = l-i
                w = G[a][i]*J[b][j]
                for k,c in enumerate(H[a-i,b-j]):
                    tail[k] += w*c
            for m,c in enumerate(geom(l)):
                w = abs(c) if bound else (-1)**(l+1)*c
                for k,y in enumerate(tail):
                    v[k+m] += w*y
        H[a,b] = v
    return H[n,n]

def table(n):
    D = comb(n,2)
    L = D+1
    bounds = gamma(n,3,3,True)
    width = ((2*max(bounds)+1).bit_length()+7)//8
    B = 1 << (8*width)
    gs = gamma(n,2+B,2+B**L)
    cols = []
    for z,bound in zip(gs,bounds):
        data = abs(z).to_bytes(width*L**2,'little')
        carry = 0
        vals = []
        for pos in range(0,len(data),width):
            u = int.from_bytes(data[pos:pos+width],'little')+carry
            carry = int(2*u>B)
            vals.append((1 if z>=0 else -1)*(u-carry*B))
        assert not carry and sum(map(abs,vals))<=bound
        cols.append(vals)
    coeff = list(zip(*cols))
    T = [[coeff[i+L*j] for j in range(L)] for i in range(L)]
    assert all(T[i][j]==T[j][i] for i in range(L) for j in range(i))
    assert tuple(gamma(n,2,2)) == T[0][0]
    assert gamma(n,4,7) == [sum(T[i][j][h]*2**i*5**j for i,j in product(range(L),repeat=2))
                             for h in range(len(cols))]
    return T

@cache
def mesh(k):
    pts = sorted({Fraction(i,32)*Fraction(2)**e for e in range(-16,14) for i in range(32,64)})
    return [(u,tuple((-u.numerator)**(k-h)*u.denominator**h for h in range(k+1))) for u in pts]

def signs(T):
    origin = T[0][0]
    k = len(origin)-1
    D = len(T)-1
    gs = [T[i][j] for i,j in sorted(product(range(D+1),repeat=2),key=lambda p:-sum(p))
          if any(T[i][j])]
    assert origin[0]>0 and origin[-1]>0 and all(g[0]>=0 and g[-1]>=0 for g in gs)
    bands = []
    for u,w in mesh(k):
        v = sum(map(mul,origin,w))
        if v:
            sig = 1 if v>0 else -1
            if not bands or bands[-1][0]!=sig:
                bands.append((sig,[]))
            bands[-1][1].append((u,w))
    if len(bands)!=k+1:
        return None
    chosen = []
    for sig,pts in bands[1:-1]:
        for u,w in sorted(pts,key=lambda pair:(pair[0].denominator,pair[0].numerator)):
            weights = tuple(sig*v for v in w)
            if all(sum(map(mul,g,weights))>=0 for g in gs):
                chosen.append(str(u))
                break
        else:
            return None
    return chosen

def split(T):
    # Bisect the compactified coordinate y=Q/(1+Q), Q=q-2.
    # In local odds t=y/(1-y), child substitutions are t=u/(2+u)
    # and t=1+2u. Clear (2+u)^D on the left. Both maps preserve signs.
    D = len(T)-1
    K = len(T[0][0])
    rows = [[x for g in row for x in g] for row in T]
    def make(right):
        out = []
        for k in range(D+1):
            inds = range(k,D+1) if right else range(k+1)
            weights = tuple(comb(i,k) if right else comb(D-i,k-i) for i in inds)
            shift = k if right else D-k
            vals = [sum(map(mul,weights,col)) << shift for col in zip(*(rows[i] for i in inds))]
            out.append([tuple(vals[j:j+K]) for j in range(0,len(vals),K)])
        return out
    return make(False),make(True)

def certify(n,limit=4):
    T = table(n)
    cert,unresolved = [],[]
    def visit(T,d,i,j):
        pts = signs(T)
        if pts is not None:
            cert.append((d,i,j,pts))
            return
        if d==limit:
            unresolved.append((d,i,j))
            return
        for a,X in enumerate(split(T)):
            for b,Y in enumerate(split(list(zip(*X)))):
                if 2*i+a <= 2*j+b:
                    visit(list(zip(*Y)),d+1,2*i+a,2*j+b)
    visit(T,0,0,0)
    print("n,r", (n,2*n-2), "degree",n-2,"certified patches",len(cert),
          "max certified depth",max((p[0] for p in cert),default=None),
          "unresolved",len(unresolved),"first unresolved",unresolved[:3],flush=True)
    if n==7 or len(cert)<=6:
        print("certificates (depth, lower dyadic indices i,j, positive magnitudes of interior negative probes)",
              cert[:20],flush=True)
    return not unresolved

assert gamma(4,2,2)==[12096,188728,226169]
start = monotonic()
for n in range(7,12):
    ok = certify(n)
    if not ok or monotonic()-start>145:
        break
```
