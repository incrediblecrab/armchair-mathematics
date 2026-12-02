```python
from collections import Counter, defaultdict
from math import comb
import sympy as sp

def direct(r, n, constraints, use_symmetry):
    E = (1 << n) - 1
    assert all(1 <= c < min(r, H.bit_count()) and n-H.bit_count() >= r-c
               for c,H in constraints)
    assert all((H & J).bit_count() <= c+k-r
               for i,(c,H) in enumerate(constraints) for k,J in constraints[:i])

    rank = bytearray(min([r, S.bit_count()] +
                         [c+(S & (E^H)).bit_count() for c,H in constraints])
                     for S in range(E+1))
    cl = list(range(E+1))
    for S in range(E-1,-1,-1):
        if rank[S] == r:
            cl[S] = E
            continue
        missing = E^S
        while missing:
            bit = missing & -missing
            if rank[S|bit] == rank[S]:
                cl[S] = cl[S|bit]
                break
            missing ^= bit
    flats = [S for S in range(E+1) if cl[S] == S]
    cells = defaultdict(int)
    for j in range(n):
        bit = 1 << j
        cells[tuple(bool(bit&H) for c,H in constraints)] |= bit
    rep = {}
    first = {}
    for F in flats:
        key = tuple((F&C).bit_count() for C in cells.values()) if use_symmetry else F
        rep[F] = first.setdefault(key,F)
    multiplicity = Counter(rep.values())
    Hstar = {E:(1,)}
    D = {E:(1,)}
    pairs = 0

    # Literal reduced-kernel inversion, with the two finite sums exchanged.
    # D[Y] = sum_{G>=Y} (-1)^rk(Y,G) H*[G,E].
    for F in sorted(multiplicity,key=rank.__getitem__,reverse=True):
        if F == E:
            continue
        rem = E^F
        mu = defaultdict(int)
        B = rem
        while B:
            mu[cl[F|B]] += (-1)**B.bit_count()
            B = (B-1)&rem
        # These are mu(F,Y) for all Y>F: summing the fiber weights up
        # to any G>F gives (1-1)^|G\F|=0 after including mu(F,F)=1.
        pairs += multiplicity[F]*len(mu)
        R = r-rank[F]
        C, numerator = [0]*(R+1), [0]*(R+1)
        for Y,v in mu.items():
            k = rank[Y]-rank[F]
            sg = (-1)**k
            a = rep[Y]
            for j,h in enumerate(Hstar[a]):
                C[j] += sg*h
            if v:
                for j,h in enumerate(D[a]):
                    numerator[k+j] += v*sg*h
        # The Y=F term in chi^rev_{F,G} is 1. Its summed contribution
        # is C; for Y>F the summed contribution is mu(F,Y)(-x)^k D[Y].
        numerator = [u+v for u,v in zip(numerator,C)]
        q, partial = [],0
        for v in numerator[:-1]:
            partial -= v
            q.append(partial)
        assert partial == numerator[-1]   # zero remainder on division by x-1
        assert q == q[::-1] and q[0] == (-1)**R*mu[E]
        Hstar[F] = tuple(q)
        D[F] = tuple(v+C[i] for i,v in enumerate(q))

    h = Hstar[rep[0]]
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g)))
    assert all(h[k] == sum(v*comb(r-1-2*j,k-j)
                           for j,v in enumerate(g) if 0<=k-j<=r-1-2*j)
               for k in range(r))
    return h,tuple(g),len(flats),len(multiplicity),pairs

def cert(p):
    t = sp.Symbol('t')
    q = sp.Poly.from_list(p[::-1],t,domain=sp.QQ).sqf_part()
    seq = q.sturm()
    def V(values):
        signs = [int(sp.sign(v)) for v in values if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return (q.degree(),V([s.LC()*(-1)**s.degree() for s in seq]),
            V([s.eval(0) for s in seq]),V([s.LC() for s in seq]))

def mask(*xs):
    return sum(1<<j for j in xs)

triple = ((5,mask(0,1,2,3,4,9,10)),(6,mask(0,1,5,6,7,8,11)),
          (7,mask(2,3,4,5,6,7,8,12)))
for n,pack,compress in ((13,triple,False),
                        (18,((6,0x1e9ff),(4,0x23600)),True)):
    h,g,f,o,pairs = direct(9,n,pack,compress)
    u = direct(9,n,(),True)[1]
    singles = [direct(9,n,(s,),True)[1] for s in pack]
    assert g == tuple(v+sum(p[i]-v for p in singles) for i,v in enumerate(u))
    if n==18:
        assert g == (5148,1481072,24708175,55989430,10375226)
    print("r,n",9,n,"caps/hex masks",[(c,hex(H)) for c,H in pack],
          "pair intersections",[(H&J).bit_count() for i,(c,H) in enumerate(pack)
                                 for k,J in pack[:i]],
          "full flats / representatives / strict comparable pairs",f,o,pairs,
          "H*",h,"G",g,"additivity exact",True,
          "squarefree degree and variations at -inf,0,+inf",
          "H*",cert(h),"G",cert(g),flush=True)
```
