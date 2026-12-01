```python
from functools import lru_cache
from math import prod
from collections import defaultdict

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def newton(values):
    a = list(values)
    out = []
    while a:
        out.append(a[0])
        a = [b-c for c,b in zip(a,a[1:])]
    return out

def mixed_discs(g,h):
    # Ordinary coefficients of disc(g+t*h), using homogeneity.
    C,E = disc(g),disc(h)
    def val(t):
        return disc(tuple(a+t*b for a,b in zip(g,h)))
    P = val(1)
    if len(g) == 3:
        return C,P-C-E,E
    M = val(-1)
    B2 = (P+M)//2-C-E
    odd = (P-M)//2
    B3,rem = divmod(val(2)-C-4*B2-16*E-2*odd,6)
    assert rem == 0
    return C,odd-B3,B2,B3,E

def templates(r):
    h = r-1
    full = (1<<h)-1
    w = [[0]*(full+1) for _ in range(h//2+1)]
    for s in range(1<<(h-1)):
        if s & (s<<1):
            continue
        d = full ^ s
        t = d
        while True:
            w[s.bit_count()][t] += (-1)**(d.bit_count()-t.bit_count())
            if not t:
                break
            t = (t-1)&d
    terms = []
    for t in range(1,full+1):
        js = [i+1 for i in range(h) if t>>i&1]
        gaps = [b-a for a,b in zip([0]+js,js)]
        terms.append((js[0],js[-1],gaps,tuple(row[t] for row in w)))
    return tuple(row[0] for row in w),terms

def q_slice(r,q,empty,terms):
    h = r-1
    e = 2 if r==6 else 4
    N = e*h
    L = [1]
    for j in range(1,r):
        L.append(L[-1]*(q**j-1))
    base = tuple(k*L[h] for k in empty)
    K = [[[0]*r for u in range(r)] for _ in base]
    for u,j,gaps,ws in terms:
        a,rem = divmod(L[h],prod(L[s] for s in gaps))
        assert not rem
        for k,w in enumerate(ws):
            K[k][u][j] += a*w

    @lru_cache(None)
    def prefix(offset,X):
        # q^n = q^r X; result[j] = L[j] B(n-offset,j).
        b = [1]
        for l in range(h):
            b.append(b[-1]*(q**(r-offset-l)*X-1))
        return tuple(b)

    @lru_cache(None)
    def matrix(X):
        factors = [q**(r-l)*X-1 for l in range(h)]
        a = [[0]*h for _ in base]
        for u in range(1,r):
            v = 1
            for j in range(u,r):
                for k,row in enumerate(a):
                    row[u-1] += K[k][u][j]*v
                if j<h:
                    v *= factors[j]
        return a

    def gamma(X,W):
        return tuple(b+sum(v*w for v,w in zip(row,W))
                     for b,row in zip(base,matrix(X)))

    def flat(X,deleted):
        return disc(gamma(X,[a-b for a,b in zip(prefix(0,X)[1:],deleted[1:])]))

    out = {}
    # Small d: X=q^(n-r). Large d: U=q^(d-r+1), V=q^(n-d-1), X=UV.
    for d in range(h):
        b = [1]
        for j in range(1,r):
            b.append(b[-1]*(q**(d-j+1)-1) if j<=d else 0)
        out["flat d="+str(d)] = newton(flat(X,b) for X in range(1,N+2))
    table = [newton(flat(U*V,prefix(1,U)) for V in range(1,N+2))
             for U in range(1,N+2)]
    out["flat d>=r-1"] = [c for col in zip(*table) for c in newton(col)]

    # Pencil: g0,g1 are the endpoints m=2 and m=q+1. Positivity
    # of all mixed discriminants suffices for all convex combinations.
    pencils = []
    for X in range(1,N+2):
        a,b,c = (prefix(i,X)[1:] for i in range(3))
        g0 = gamma(X,[v-(q-1)*w+(q-2)*y for v,w,y in zip(a,b,c)])
        g1 = gamma(X,[v-y for v,y in zip(a,c)])
        if q==2 and X==1:
            ref = (9765,81252,78335) if r==6 else (615195,6600833,11353866,1747565)
            assert g0 == tuple(L[h]*v for v in ref)
        pencils.append(mixed_discs(g0,g1))
    out["pencil"] = [v for col in zip(*pencils) for v in newton(col)]
    return out

for r in (6,7):
    e = 2 if r==6 else 4
    # After scaling gamma by L[r-1], degree_q(gamma)<=r(r-1)+1:
    # each nonempty flag ending at j has numerator degree <=
    # j*r-j*(j-1)/2+1 and denominator degree >= j before scaling.
    bound = e*(r*(r-1)+1)
    empty,terms = templates(r)
    slices = defaultdict(list)
    for q in range(2,2+bound+1):
        for k,row in q_slice(r,q,empty,terms).items():
            slices[k].append(row)
    for k,rows in slices.items():
        neg = zero = pos = 0
        first = None
        max_q_order = -1
        for idx,col in enumerate(zip(*rows)):
            for i,c in enumerate(newton(col)):
                if c<0:
                    neg += 1
                    if first is None:
                        first = (idx,i,c.bit_length())
                elif c==0:
                    zero += 1
                else:
                    pos += 1
                if c:
                    max_q_order = max(max_q_order,i)
        print("r",r,k,"Newton coefficients (+,0,-)",(pos,zero,neg),
              "constant positive",rows[0][0]>0,"max q order",max_q_order,
              "first negative (column,q-order,bitlength)",first,flush=True)
```
