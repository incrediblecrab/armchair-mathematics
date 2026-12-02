```python
from itertools import product
from functools import cache
from fractions import Fraction as Q
from math import comb, prod
import sympy as sp

def addW(out, p, k, w):
    s = (-1)**k * w
    for i, a in enumerate(p):
        for j in range(k + 1):
            out[i+j] += s*a

@cache
def J(q, L):
    n = q + 2*len(L)
    if not n:
        return (1,)
    out = [0]*(n+1)
    for z in product(range(3), repeat=len(L)):
        B = tuple(m for m,v in zip(L,z) if v == 2)
        u = z.count(1)
        w = prod(m for m,v in zip(L,z) if v == 1)
        for j in range(q+1):
            k = n - j - u - 2*len(B)
            if k:
                addW(out, J(j+u,B), k, -comb(q,j)*w)
    return tuple(out)

@cache
def G(scales, counts, r):
    h = [0]*r
    opts = [[(s,f,comb(n,f)*comb(n-f,s)*m**s)
             for f in range(min(n,(r-1)//2)+1)
             for s in range(min(n-f,r-1-2*f)+1)]
            for m,n in zip(scales,counts)]
    for z in product(*opts):
        q = sum(s for s,f,w in z)
        f = sum(v for s,v,w in z)
        k = r-1-q-2*f
        if k >= 0:
            L = tuple(m for m,(_,v,_) in zip(scales,z) for _ in range(v))
            addW(h,J(q,L),k,prod(w for s,v,w in z))
    g = []
    for i in range((r-1)//2+1):
        a = h[i]
        g.append(a)
        for j in range(r-2*i):
            h[i+j] -= a*comb(r-1-2*i,j)
    assert not any(h)
    return tuple(g)

# Rational grid for isolating the magnitudes of negative gamma roots.
grid = [Q(0)] + [Q(32+j,32)*Q(2)**e for e in range(-24,13) for j in range(32)]
gridpairs = [(v.numerator,v.denominator) for v in grid]
def signat(g, i):
    p,q = gridpairs[i]
    v, powq = g[-1], 1
    for a in reversed(g[:-1]):
        powq *= q
        v = -p*v + powq*a
    return (v>0)-(v<0)

t = sp.symbols("t")
def fallback(g, context):
    P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ)
    S = P.sqf_part()
    if P.eval(0) == 0 or S.count_roots(-sp.oo,0) != S.degree():
        print("STURM ALERT",context,"gamma",g,"squarefree degree",S.degree(),
              "negative roots",S.count_roots(-sp.oo,0),flush=True)
        raise SystemExit
    intervals = []
    for (a,b),m in P.intervals(eps=sp.Rational(1,10**18)):
        intervals.extend([(-Q(b),-Q(a))]*m)
    return sorted(intervals)

def separators(g):
    brackets = []
    a, sa = 0, 1
    for b in range(1,len(grid)):
        sb = signat(g,b)
        if sb:
            if sb != sa:
                brackets.append((a,b))
            a,sa = b,sb
    assert len(brackets) == len(g)-1
    return [0]+[(A[1]+B[0])//2 for A,B in zip(brackets,brackets[1:])]+[len(grid)-1]

def isolate(g, sep, context):
    signs = [signat(g,i) for i in sep]
    if signs != [(-1)**i for i in range(len(sep))]:
        return fallback(g, context), False
    intervals = []
    for j,(a,b) in enumerate(zip(sep,sep[1:])):
        while b-a > 1:
            c = (a+b)//2
            s = signat(g,c)
            if not s:
                a = b = c
            elif s == signs[j]:
                a = c
            else:
                b = c
        intervals.append((grid[a],grid[b]))
    return intervals, True

def assess(g,sep,context):
    I, common = isolate(g,sep,context)
    lo = min(B[0]/A[1] for A,B in zip(I,I[1:]))
    hi = min(B[1]/A[0] for A,B in zip(I,I[1:]))
    return lo,hi,common

for d in (3,4,5):
    r = 2*d
    nv = ne = boxes = fullboxes = profilepoints = 0
    bestV = bestE = None
    for scales in ((2,5,17),(2,19,997),(3,53,10007)):
        for ns in sorted({(1,2,d-2),(2,2,2),(2,3,4),(3,3,3)}):
            assert sum(ns)>d
            profiles = [v for v in product(*(range(n+1) for n in ns)) if sum(v)==d]
            M = [prod(comb(n,k) for n,k in zip(ns,v)) for v in profiles]
            C = [G(scales,v,r) for v in profiles]
            base = G(scales,ns,r)
            sep = separators(base)
            info = (scales,ns)
            local = None
            common = True
            g = list(base)
            prev = 0
            for i in range(1<<len(M)):
                mask = i^(i>>1)
                if i:
                    bit = mask^prev
                    j = bit.bit_length()-1
                    step = -M[j] if mask&bit else M[j]
                    g = [a+step*b for a,b in zip(g,C[j])]
                lo,hi,ok = assess(g,sep,(r,info,profiles,M,mask))
                common &= ok
                entry = (hi,lo,mask,tuple(g))
                if local is None or entry < local:
                    local = entry
                prev = mask
                nv += 1
            boxes += 1
            if common:
                fullboxes += 1
                profilepoints += prod(n+1 for n in M)
            hi,lo,mask,g0 = local
            record = (hi,lo,info,mask,g0)
            if bestV is None or record < bestV:
                bestV = record

            # On every incident edge of the closest screened vertex, test
            # every interior integer count, not just endpoints or midpoints.
            for j,n in enumerate(M):
                step = 1 if mask>>j&1 else -1
                for h in range(1,n):
                    gg = tuple(a+step*h*b for a,b in zip(g0,C[j]))
                    actual = n-h if step==1 else h
                    lo,hi,_ = assess(gg,sep,(r,info,profiles,M,mask,j,actual))
                    record = (hi,lo,info,mask,profiles[j],actual,gg)
                    if bestE is None or record < bestE:
                        bestE = record
                    ne += 1
    print("rank",r,"boxes",boxes,"vertices",nv,"interior edge checks",ne,
          "boxes with common rational separators",fullboxes,
          "profile-count vectors certified there (sum by box)",profilepoints)
    print("closest screened vertex (ratio upper,lower,scales/counts,mask,gamma):",bestV)
    print("closest screened edge point (same, varying profile/count,gamma):",bestE,flush=True)
```
