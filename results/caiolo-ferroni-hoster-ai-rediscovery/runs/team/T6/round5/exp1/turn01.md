```python
from math import comb, gcd
from functools import reduce
from fractions import Fraction
import sympy as sp

cases = [(4,5), (4,7), (5,7), (4,11), (5,11)]
A = [[1]]
for r in range(1, max(k*q for k,q in cases)-2):
    p = [0]*r
    for j,c in enumerate(A[-1]):
        p[j] += (j+1)*c
        if j+1 < r:
            p[j+1] += (r-1-j)*c
    A.append(p)

def one_line(n,m):
    # A dual subset contains a marked and b unmarked points.
    def rank(a,b):
        u,v = m-a,n-m-b
        return a+b-3+min(u+v, 2 if v == 0 else 3)

    B = [[comb(a,c) for c in range(a+1)] for a in range(n+1)]
    flats = []
    for a in range(m+1):
        for b in range(n-m+1):
            R = rank(a,b)
            if (a<m and rank(a+1,b)==R) or (b<n-m and rank(a,b+1)==R):
                continue
            if a+b == 0:
                flats.append((0,0,0,[1]))
                continue
            top = a+b == n
            delta = [0]*(R+2)
            if top:
                h = [0]*(R+1)
            for c,d,s,f in flats:
                if c>a or d>b:
                    continue
                gap = R-s
                assert gap > 0
                w = B[a][c]*B[b][d]*(1 if gap%2 else -1)
                # Prop. 4.6: add w*f*(1+x+...+x^gap) by range updates.
                for j,v in enumerate(f):
                    y = w*v
                    delta[j] += y
                    delta[j+gap+1] -= y
                    if top:
                        h[j+gap] -= y  # Prop. 4.7, excluding top
            f = []
            acc = 0
            for v in delta[:-1]:
                acc += v
                f.append(acc)
            assert f == f[::-1] and acc+delta[-1] == 0
            if top:
                h = [v+y for v,y in zip(h,f)]
                assert h[-1] == 0 and h[:-1] == h[:-1][::-1]
                return h[:-1]
            flats.append((a,b,R,f))
    raise AssertionError("missing top")

def uniform_formula(n):
    r = n-3
    h = [comb(n-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        w = comb(n,j)*comb(n-j-1,r-j-1)
        for t,c in enumerate(A[j]):
            for d in range(1,r-j):
                h[t+d] += w*c
    return h

def gamma(h):
    d = len(h)-1
    v = h[:]
    out = []
    for j in range(d//2+1):
        c = v[j]
        out.append(c)
        for z in range(d-2*j+1):
            v[j+z] -= c*comb(d-2*j,z)
    assert not any(v)
    return out

def prim(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = reduce(gcd,p,0)
    return [v//d for v in p]

def rem(a,b):
    # Rational remainder up to a strictly positive factor.
    a = prim(a[:])
    while len(a) >= len(b):
        shift = len(a)-len(b)
        g = gcd(a[-1],b[-1])
        u = abs(b[-1])//g
        v = (a[-1]//g)*(1 if b[-1]>0 else -1)
        a = [u*t for t in a]
        for j,c in enumerate(b):
            a[j+shift] -= v*c
        a = prim(a)
    return a

def chain(a,b):
    seq = [prim(a[:])]
    b = prim(b[:])
    while b:
        seq.append(b)
        b = [-v for v in rem(seq[-2],b)]
    return seq

def sturm_negative(p):
    seq = chain(p,[j*p[j] for j in range(1,len(p))])
    def variations(xs):
        signs = [v>0 for v in xs if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    left = variations([s[-1]*(-1)**(len(s)-1) for s in seq])
    right = variations([s[0] for s in seq])
    return left-right, len(p)-len(seq[-1])

def pencil(u,v,w,i,j):
    return [a+i*b+j*c for a,b,c in zip(u,v,w)]

def test(k,q):
    n = k*q
    r = n-3
    h0,hq,hk = [one_line(n,m) for m in (0,q,k)]
    assert h0 == uniform_formula(n)
    u = gamma(h0)
    v = [a-b for a,b in zip(gamma(hq),u)]
    w = [a-b for a,b in zip(gamma(hk),u)]
    assert (v[0],w[0]) == (-comb(q,3),-comb(k,3))
    E = gamma(A[r])
    g = len(E)-1
    corners = {(i,j):pencil(u,v,w,i,j) for i in (0,k) for j in (0,q*q)}
    # All positive leading coefficients and degrees g,g-1,...,0 certify
    # sign(P(-e_l))=sign(E'(-e_l)) simultaneously at all Eulerian roots.
    passes = {}
    for ij,p in corners.items():
        seq = chain(E,rem(p,E))
        passes[ij] = (p[-1]>0 and len(seq)==g+1 and
                      all(len(s)==g+1-z and s[-1]>0 for z,s in enumerate(seq)))
    print("k,q,n,g",k,q,n,g,"corner Euclidean certificates",passes,
          "min constant,leading",min(p[0] for p in corners.values()),
          min(p[-1] for p in corners.values()),flush=True)

    # Independently isolate the Eulerian roots and bound signed evaluations
    # using monotonicity of each monomial on a positive dyadic interval.
    x = sp.Symbol('x')
    scale = 1<<256
    mag = sp.Poly.from_list([(-1)**j*E[j] for j in range(g,-1,-1)],x,domain=sp.ZZ)
    intervals = mag.intervals(eps=sp.Rational(1,scale))
    assert len(intervals)==g and all(mult==1 and a>0 for (a,b),mult in intervals)
    ratios = []
    directions = [[],[]]
    fails = []
    for ell,((a,b),_) in enumerate(intervals,1):
        L,U = int(sp.floor(scale*a)),int(sp.ceiling(scale*b))
        lo = [(L**j) << (256*(g-j)) for j in range(g+1)]
        hi = [(U**j) << (256*(g-j)) for j in range(g+1)]
        def bound(p):
            aa = bb = 0
            for j,c in enumerate(p):
                t = c*(-1)**(ell-1+j)
                aa += t*(lo[j] if t>=0 else hi[j])
                bb += t*(hi[j] if t>=0 else lo[j])
            return aa,bb
        ul,uh = bound(u)
        assert ul>0
        for direction,corr in zip(directions,(v,w)):
            l,h = bound(corr)
            direction.append("+" if l>0 else "-" if h<0 else "?")
        for ij,p in corners.items():
            l,h = bound(p)
            if l<=0:
                fails.append((ij,ell,"negative" if h<0 else "unresolved"))
            elif ij==(0,0):
                ratios.append((Fraction(1),Fraction(1),ij,ell))
            else:
                ratios.append((Fraction(l,uh),Fraction(h,ul),ij,ell))
    print("oriented correction signs (q,k):",*map("".join,directions))
    print("corner/isolator failures:",fails)
    if not fails:
        assert all(passes.values())
        ml,mh = min(t[0] for t in ratios),min(t[1] for t in ratios)
        locations = [(ij,ell) for l,h,ij,ell in ratios if l<=mh]
        print("floor(10^9 * minimum signed corner/uniform ratio), lower and upper:",
              (10**9*ml).__floor__(),(10**9*mh).__floor__(),
              "minimizer candidates",locations[:8],"of",len(locations))
    if n==20:
        print("n=20 ascending Gamma uniform, Cq, Ck:",u,v,w)
    if all(passes.values()):
        print("certified integer pairs",(k+1)*(q*q+1),flush=True)
        return
    total = 0
    for i in range(k+1):
        for j in range(q*q+1):
            p = pencil(u,v,w,i,j)
            nh,dh = sturm_negative(prim(p[:]))
            if nh<dh:
                H = [a+i*(b-a)+j*(c-a) for a,b,c in zip(h0,hq,hk)]
                print("HIT k,q,i,j",k,q,i,j,"H ascending",H,
                      "H negative count,square-free degree",sturm_negative(H),flush=True)
                return
            total += 1
    print("integer Sturm exclusions",total,flush=True)

for k,q in cases:
    test(k,q)
```
