```python
from math import comb, factorial, gcd, lcm, cos, pi
from fractions import Fraction
from itertools import accumulate
from bisect import bisect_left
from time import monotonic
from sympy import primerange

# Close the finite gap left by the q>=2048 certificate, for every rank <=80.
N, L, guard = 80, 212, 232
start = monotonic()
fac = [factorial(n) for n in range(N+1)]
width = (fac[N].bit_length()+7)//8
B = 8*width
mask = (1 << (B*(L+1))) - 1
assert 8**L >= fac[N] << guard

def shift(v,i):
    return ((v << (B*i)) & mask) if v else 0

def unpack(v):
    raw = v.to_bytes(width*(L+1),"little")
    return [int.from_bytes(raw[i:i+width],"little") for i in range(0,len(raw),width)]

# As in the preceding run, build [u^j z^k]R_n through j=L exactly.
coeff = [None, [[1]], [[1]]]
A, T = [[1],[0]], [[1],[0]]
for n in range(3,N+1):
    d,e = (n-1)//2,len(T[0])
    prefix,suffix = [sum(col) for col in zip(*A)],[0]*e
    na,nt = [None]*n,[None]*n
    for i in reversed(range(n)):
        if i<n-1:
            suffix = [v+w for v,w in zip(suffix,T[i])]
            prefix = [v-w for v,w in zip(prefix,A[i])]
        ar = [shift(v,i) for v in suffix]+[0]*(d+1-e)
        tr = ar.copy()
        if i:
            for k in range(min(e,d)):
                tr[k+1] += shift(prefix[k],i-1)
        na[i],nt[i] = ar,tr
    A,T = na,nt
    coeff.append([unpack(sum(col)) for col in zip(*T)])
    assert [a[0] for a in coeff[n]] == [comb(n-1-k,k) for k in range(d+1)]
del A,T,na,nt

def exact_R(q,N):
    H,row = [[1]],[1]
    pw = [q**i for i in range(N+1)]
    mu = [q**comb(i,2) for i in range(N+1)]
    for n in range(1,N+1):
        row = [1]+[row[j-1]+pw[j]*row[j] for j in range(1,n)]+[1]
        delta = [0]*(n+1)
        for j in range(n-1):
            w = row[j]*mu[n-j]
            for i,b in enumerate(H[j]):
                v = w*b
                delta[i+1] += v
                delta[i+n-j] -= v
        h = list(accumulate(delta))[:n]
        h[0] += mu[n]
        assert h==h[::-1]
        H.append(h)
        g = []
        for k in range((n-1)//2+1):
            g.append(h[k]-sum(b*comb(n-1-2*i,k-i) for i,b in enumerate(g)))
        a = [v*pw[k] for k,v in enumerate(g)]
        c = gcd(*a)
        yield [v//c for v in a]

def truncated_R(q,n,powers):
    # g[k] <= q^m [z^k]R_n(1/q,z) <= g[k]+err.
    # All coefficients count eligible permutations; each omitted permutation
    # contributes at most 1/q to this scaled value.
    m = min(comb(n,2),bisect_left(powers,fac[n]<<guard))
    assert m<=L
    g = []
    for a in coeff[n]:
        v = 0
        for c in a[:m+1]:
            v = v*q+c
        g.append(v)
    return g, (fac[n] if m<comb(n,2) else 0)

bits = 30
unit = 1<<bits
sites = {n:[round(unit*4*cos(pi*(i+.5)/n)**2) for i in range(1,(n-1)//2)]
         for n in range(1,N+1)}

def verifies(g,err,pts):
    # F(y)=y^d R(-1/y). Test alternating signs at decreasing positive dyadics
    # between +infinity and 0. The endpoints have known signs from g[0],g[d].
    d = len(g)-1
    if len(pts)!=max(0,d-1) or min(g)<=0:
        return False
    if pts and (pts[-1]<=0 or any(a<=b for a,b in zip(pts,pts[1:]))):
        return False
    h = [(-1)**k*(v << (bits*k)) for k,v in enumerate(g)]
    for i,a in enumerate(pts,1):
        v = h[0]
        for c in h[1:]:
            v = v*a+c
        bound = (err*(d+1)) << (d*max(bits,a.bit_length()))
        if (-1)**i*v <= bound:
            return False
    return True

def separators(g,extra):
    d = len(g)-1
    bins = [comb(d,i) for i in range(d+1)]
    common = lcm(*bins)
    a = [(-1)**i*v*(common//b) for i,(v,b) in enumerate(zip(g,bins))]
    stack,boxes = [(a,0,0,None)],[]
    while stack:
        a,j,h,steps = stack.pop()
        signs = [v>0 for v in a if v]
        var = sum(x!=y for x,y in zip(signs,signs[1:]))
        if not var:
            continue
        if var==1:
            if steps is None:
                steps=extra
            if steps==0:
                boxes.append((Fraction(j,1<<h),Fraction(j+1,1<<h)))
                continue
        if h>80:
            return []
        left,right = [],[]
        for k in range(d,-1,-1):
            left.append(a[0]<<k)
            right.append(a[-1]<<k)
            a = [x+y for x,y in zip(a,a[1:])]
        if left[-1]==0:
            s = Fraction(2*j+1,2<<h)
            boxes.append((s,s))
        t = None if steps is None else steps-1
        stack.extend([(left,2*j,h+1,t),(right[::-1],2*j+1,h+1,t)])
    boxes.sort()
    mids = [(a[1]+b[0])/2 for a,b in zip(boxes,boxes[1:])]
    return [round(unit*(1/s-1)) for s in mids]

fields = set()
for p in primerange(2,2048):
    q = int(p)
    while q<2048:
        fields.add(q)
        q *= int(p)
fields = sorted(fields)
pairs = roots = 0
for idx,q in enumerate(fields,1):
    exact = exact_R(q,N) if q<8 else None
    powers = [q**i for i in range(L+1)]
    for n in range(1,N+1):
        g,err = (next(exact),0) if exact is not None else truncated_R(q,n,powers)
        pts = sites[n]
        if not verifies(g,err,pts):
            for extra in (3,10):
                pts = separators(g,extra)
                if verifies(g,err,pts):
                    break
            else:
                import sympy as sp
                z = sp.Symbol("z")
                a = list(exact_R(q,n))[-1]
                f = sp.Poly.from_list(a[::-1],z,domain=sp.ZZ)
                counts = [(p.degree(),m,int(p.count_roots(-sp.oo,0)))
                          for p,m in f.sqf_list()[1]]
                print("Exact fallback q,r,(square-free degree,multiplicity,negative count):",
                      q,n,counts,flush=True)
                if sum(m*c for _,m,c in counts)!=f.degree():
                    print("COUNTEREXAMPLE PG(%d,%d)"%(n-1,q),flush=True)
                    raise SystemExit
                pts = sites[n]
            sites[n] = pts
        pairs += 1
        roots += len(g)-1
    if idx<=5 or idx%40==0 or idx==len(fields):
        print("All prime powers through",q,"ranks 1..80:",
              idx,"fields;",pairs,"pairs;",roots,"negative gamma roots;",
              round(monotonic()-start,1),"seconds",flush=True)
    if monotonic()-start>275:
        break
```
