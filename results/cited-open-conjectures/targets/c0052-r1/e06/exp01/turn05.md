```python
from math import comb, gcd
from functools import reduce
from fractions import Fraction as R
from time import monotonic

# Match the degrees, parities, and pencils of the symmetric failures.
# Use integer sign meshes rather than computing a large rational Sturm chain.
start = monotonic()

def oneblock(r):
    n = r//2
    L = [comb(r-1-i,i) for i in range((r-1)//2+1)][::-1]
    C = [r*comb(r-i,i)//(r-i) for i in range(n+1)][::-1]
    H = {}
    for i,li in enumerate(L):
        for j in range(n-i+1):
            h,rem = divmod(li*C[j]*C[n-i-j],r)
            assert rem == 0
            H[i,j] = h
    return H

def single(H,n,p):
    from collections import defaultdict
    G = defaultdict(int)
    for (i,j),h in H.items():
        k = n-i-j
        if p:
            G[i,j+1] += (1+2*k)*h
            G[i,j] += (1+2*j)*h
            if i: G[i-1,j+1] += 2*i*h
        else:
            G[i,j] += (1+2*i)*h
            if j: G[i+1,j-1] += 2*j*h
            if k: G[i+1,j] += 2*k*h
    return G

def double(H,n,p):
    G = single(single(H,n,p),n+p,1-p)
    for (i,j),h in H.items():
        G[i+1,j] += (2*p+2*(n-i))*h
        G[i,j+1] += (1+2*(n-j))*h
        G[i,j] += (1+2*(i+j))*h
    assert all(v%2==0 for v in G.values())
    return {key:v//2 for key,v in G.items() if v}

def primitive(co):
    g = reduce(gcd,co)
    return [v//g for v in co]

# t=a/b<0 is the boundary intercept (X,Y,Z)=(t,0,1).
# The bounded equal-slope pencil is (z-1,z-b/(b-a),z), 0<=z<=1.
# Use its Bernstein form on this interval, then convert to power basis.
def pencil(H,d,t):
    a,b = t.as_integer_ratio()
    B = b-a
    h = []
    scale = 1
    for j in range(d,-1,-1):
        g = [0]*(len(h)+1)
        for k,v in enumerate(h):
            g[k] -= b*v
            g[k+1] -= a*v
        for i in range(d-j+1):
            g[d-j-i] += (-scale if i%2 else scale)*H.get((i,j),0)
        h = g
        scale *= B
    h = primitive(h)
    co = [0]*(d+1)
    for i,v in enumerate(h):
        c = 1
        for k in range(d-i+1):
            co[i+k] += c*v
            if k<d-i: c = -c*(d-i-k)//(k+1)
    assert co[-1] != 0
    return primitive(co)

def fixed_evaluator(co,bits):
    d = len(co)-1
    terms = [v << (bits*(d-i)) for i,v in enumerate(co)][::-1]
    def ev(num):
        value = terms[0]
        for c in terms[1:]:
            value = value*num+c
        return (value>0)-(value<0)
    return ev

def certify(co):
    d = len(co)-1
    for extra in (1,2,3,4):
        k = (d-1).bit_length()+extra
        m = 1<<k
        den = 2*m*m
        ev = fixed_evaluator(co,2*k+1)
        # Exact two-sided quadratic mesh, especially fine near both ends.
        left = [j*j for j in range(m+1)]
        grid = left+[den-x for x in reversed(left[:-1])]
        signs = [ev(x) for x in grid]
        lower = signs.count(0)+sum(x*y<0 for x,y in zip(signs,signs[1:]))
        if lower == d:
            return d,m
    return lower,m

def nearby(H,n,center):
    # Targets are selected by actual sign changes of DH(t,0,1).
    co = [0]*n
    for i in range(n+1):
        h = H.get((i,0),0)
        if i: co[i-1] += i*h
        if i<n: co[i] += (n-i)*h+H.get((i,1),0)
    bits = 11
    ev = fixed_evaluator(co,bits)
    den = 1<<bits
    mid = int(center*den//1)
    values = {center}
    for lo,step in ((mid,-1),(mid+1,1)):
        last = ev(lo)
        for offset in range(1,den):
            j = lo+step*offset
            if j>=0: break
            v = ev(j)
            if v*last<=0:
                values.add(R(2*j-step,2*den))
                break
            last = v
    return sorted(values)

# Sanity check the normalization exactly on a nonsymmetric example.
H = {(2,0):3,(0,1):2,(1,1):5}
co = pencil(H,2,R(-8,15))
raw = []
for z in (0,1,2,3):
    X,Y,Z = 23*(z-1),23*z-15,23*z
    raw.append(3*X*X+2*Y*Z+5*X*Y)
vals = [sum(v*z**i for i,v in enumerate(co)) for z in (0,1,2,3)]
assert all(raw[0]*v==vals[0]*r for r,v in zip(raw,vals))

cases = [(65,0,0),(295,1,0),(106,0,0),(306,1,0),
         (65,0,6),(295,1,6),(106,0,12),(306,1,12)]
tested = total = 0
for n,p,k in cases:
    N = 2*n+p
    r = N-k
    H = oneblock(r)
    for j in range(k):
        H = single(H,(r+j)//2,(r+j)%2)
    G = double(H,n,p)
    center = R(-8,15) if n==65 else R(-37,76) if n==295 else R(-1,2)
    for axis,hh,gg,t0 in (("Y",H,G,center),
            ("X",{(j,i):v for (i,j),v in H.items()},
                 {(j,i):v for (i,j),v in G.items()},R(-1,5))):
        for t in nearby(hh,n,t0):
            co = pencil(gg,n+1,t)
            nr,m = certify(co)
            tested += 1
            total += nr
            print("(r,ones,2)",(r,k,2),"axis",axis,"t",t,
                  "degree",n+1,"distinct certified",nr,"mesh m",m,
                  "cumulative",tested,total,"seconds",int(monotonic()-start),flush=True)
            if nr != n+1:
                import sympy as sp
                z = sp.Symbol("z")
                f = sp.Poly.from_list(co[::-1],z,domain=sp.ZZ)
                # A mesh miss alone is not a failure.
                sf = f.sqf_part()
                actual = len(sf.intervals(sqf=True))
                print("exact fallback: squarefree degree, real count",sf.degree(),actual,flush=True)
                if actual != sf.degree():
                    for i in range(n+2):
                        row = sp.Poly.from_list([G.get((i,j),0) for j in range(n+1-i,-1,-1)],z)
                        if row.is_zero: continue
                        q = row.sqf_part()
                        if len(q.intervals(sqf=True))<q.degree():
                            st = q.sturm()
                            def V(e):
                                ss = [sp.sign(g.LC())*e**g.degree() for g in st]
                                return sum(x!=y for x,y in zip(ss,ss[1:]))
                            print("ROW FAILURE",r,k,2,i,row.all_coeffs(),q.degree(),V(-1),V(1),flush=True)
                    raise SystemExit
            if monotonic()-start > 210:
                raise SystemExit
```
