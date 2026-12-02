```python
from functools import cache
from itertools import product
from math import comb
from time import monotonic
import sympy as sp

specs = [(1,1,1,2), (1,1,3,2), (1,2,3,2), (2,1,4,2)]

@cache
def gauss(n,k,q):
    if k == 0 or k == n:
        return 1
    return gauss(n-1,k-1,q) + q**k*gauss(n-1,k,q)

def model(spec):
    d,e,D,E = spec
    f,h = d+e,D+E
    blocks = (d,D-d,7-D,e,E-e,2-E)
    profiles = list(product(*(range(n+1) for n in blocks)))
    states = []
    for p in profiles:
        u,v = f-p[0]-p[3], h-p[0]-p[1]-p[3]-p[4]
        if u:
            pairs = [(i,j) for i in range(u) for j in range(v-i)]
        elif v:
            pairs = [(-1,j) for j in range(v)]
        else:
            pairs = [(-1,-1)]
        for i,j in pairs:
            states.append((sum(p)+max(0,i)+max(0,j),p,i,j))
    states.sort()
    @cache
    def inside(p,P):
        if any(x>y for x,y in zip(p,P)):
            return None
        power,factors = 0,[]
        for offset,w in ((0,1),(3,2)):
            free = 0
            for x,y in zip(p[offset:offset+3],P[offset:offset+3]):
                power += w*x*free
                free += y-x
                if 0 < x < y:
                    factors.append((y,x,w))
        return power,tuple(sorted(factors))
    def batch(i,I):
        if I == -1:
            return 1,max(i,0)
        return (comb(I,i),0) if 0<=i<=I else (0,0)
    weights,rows = {},[]
    for idx,(r,P,I,J) in enumerate(states):
        row = []
        for n,(k,p,i,j) in enumerate(states[:idx]):
            if k>=r:
                continue
            g = inside(p,P)
            if g is None:
                continue
            m,l = batch(i,I)
            v,z = batch(j,J)
            if m*v:
                w = weights.setdefault((g,m*v),len(weights))
                row.append((r-k,n,w,l+f*z))
        rows.append((r,row))
    return f,h,list(weights),rows

def invert(q,M,sizes=None):
    f,h,keys,rows = M
    weights = []
    for (power,factors),m in keys:
        v = q**power*m
        for n,k,w in factors:
            v *= gauss(n,k,q**w)
        weights.append(v)
    Q = 1<<(q-1).bit_length()
    bits = 32 + 9*(Q**7+Q**2+20+(sum(sizes) if sizes else 0)).bit_length()
    T = 1<<bits
    if sizes is not None:
        a,b = sizes
        factor = [comb(a,z%f)*comb(b,z//f) for z in range(f*h)]
    V = [1]
    for r,row in rows[1:]:
        A = [0]*(r+1)
        if sizes is None:
            for gap,n,w,z in row:
                A[gap] += (V[n]*weights[w]) << (bits*10*z)
        else:
            for gap,n,w,z in row:
                A[gap] += V[n]*weights[w]*factor[z]
        top = int(r==9)
        v = acc = 0
        for k in range(r-top,-1,-1):
            gap = k+top
            acc += A[gap] if gap%2 else -A[gap]
            v = (v<<bits)+acc
        V.append(v)
    out = []
    for z in range(f*h if sizes is None else 1):
        H = []
        for _ in range(10):
            c = v%T
            if c>=T//2:
                c-=T
            H.append(c)
            v=(v-c)>>bits
        assert H[9]==0 and H[:9]==H[8::-1]
        g = []
        for k in range(5):
            g.append(H[k]-sum(c*comb(8-2*i,k-i) for i,c in enumerate(g)))
        out.append(tuple(g))
    assert not v
    return out if sizes is None else out[0]

def diffs(v):
    a = list(v)
    out = []
    while a:
        out.append(a[0])
        a = [y-x for x,y in zip(a,a[1:])]
    return out

def invariants(g):
    e,d,c,b,a = g
    # Power sums of the roots of the monic rescaling a^3 G(y/a).
    m1 = -b
    m2 = b*b-2*a*c
    m3 = -b**3+3*a*b*c-3*a*a*d
    m4 = b**4-4*a*b*b*c+2*a*a*c*c+4*a*a*b*d-4*a**3*e
    D2 = 4*m2-m1*m1
    D3 = D2*m4-4*m3*m3+2*m1*m2*m3-m2**3
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return e,a,D2,D3,4*I**3-J**2

def sturm(g):
    t = sp.Symbol('t')
    p = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ).sqf_part()
    seq = p.sturm()
    def variations(xs):
        xs = [sp.sign(x) for x in xs if x]
        return sum(x!=y for x,y in zip(xs,xs[1:]))
    return (p.degree(),variations([s.LC()*(-1)**s.degree() for s in seq]),
            variations([s.eval(0) for s in seq]))

for spec in specs:
    start = monotonic()
    M = model(spec)
    f,h = M[:2]
    base = [invert(q,M) for q in range(2,27)]
    if spec==specs[0]:
        assert invert(2,M,(2,3))[0]==75497472
    # Each gamma entry has q-degree <= 21+2, and batch degrees <= f-1,h-1.
    pol = [[diffs(v[z][k] for v in base) for k in range(5)] for z in range(f*h)]
    assert all(c.pop()==0 for row in pol for c in row)
    nq,na,nb = 139,6*(f-1)+1,6*(h-1)+1
    chA = [[comb(a,i) for i in range(f)] for a in range(na)]
    chB = [[comb(b,j) for j in range(h)] for b in range(nb)]
    tables = [[] for _ in range(5)]
    failure = None
    for s in range(nq):
        chQ = [comb(s,k) for k in range(24)]
        rows = [tuple(sum(x*y for x,y in zip(c,chQ)) for c in row) for row in pol]
        slab = []
        for a in range(na):
            U = [tuple(sum(chA[a][i]*rows[i+j*f][k] for i in range(f))
                       for k in range(5)) for j in range(h)]
            seq = []
            for b in range(nb):
                g = tuple(sum(chB[b][j]*U[j][k] for j in range(h)) for k in range(5))
                v = invariants(g)
                if min(v)<=0 and failure is None and len(sp.factorint(s+2))==1:
                    assert invert(s+2,M,(a,b))==g
                    failure = (s+2,a,b,g,sturm(g))
                seq.append(v)
            slab.append([diffs(v[k] for v in seq) for k in range(5)])
        for k,table in enumerate(tables):
            table.append([diffs(slab[a][k][j] for a in range(na)) for j in range(nb)])
    print("support",spec,"grid dimensions (q-2,a,b)",(nq,na,nb),
          "directly reinverted nonpositive invariant",failure,flush=True)
    for name,table in zip(("g0","g4","Hermite2","Hermite3","27disc"),tables):
        pos = neg = 0
        first = None
        deg = [0,0,0]
        for j in range(nb):
            for i in range(na):
                for k,v in enumerate(diffs(table[s][j][i] for s in range(nq))):
                    if v:
                        pos += v>0
                        neg += v<0
                        deg = [max(deg[0],k),max(deg[1],i),max(deg[2],j)]
                    if v<0 and first is None:
                        first = (k,i,j,v)
        print(name,"positive/negative Newton coefficients",(pos,neg),
              "degrees",deg,"constant",table[0][0][0],
              "first negative",first,flush=True)
    print("seconds",round(monotonic()-start,1),flush=True)
```
