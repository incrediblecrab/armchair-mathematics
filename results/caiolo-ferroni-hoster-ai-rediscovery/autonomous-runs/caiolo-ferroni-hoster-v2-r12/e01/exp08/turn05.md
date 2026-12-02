```python
from math import comb, factorial
from operator import mul
from fractions import Fraction
from time import monotonic
import sympy as sp

start = monotonic()
R = 160
T = {r: [tuple(comb(r-1-2*i, k-i) for i in range(k))
         for k in range((r-1)//2+1)] for r in range(3,R+1)}

def kernel_gammas(m, first):
    # Independent of the first-kind B,V algorithm: Z is the aggregated
    # zeta matrix, indexed by decreasing upper-interval rank (corank).
    # C_ij=(-1)^(i-j) Z_ij; C_x,ij=x^(i-j) C_ij.
    # The dual kernel is C_x^{-1} C. Definition 2.4 gives
    # (x C_x-C) H* = (x-1) C_x. Compute its column with top index 0.
    z, mass, tri, bound = [1], [1], [], 1
    for r in range(1,R+1):
        z = [(1+j*m)*a+b for j,(a,b) in enumerate(zip(z+[0],[0]+z))]
        absweights = [a*v for a,v in zip(z,mass)]
        zsigned = [a if (r-j)%2 else -a for j,a in enumerate(z[:-1])]
        s = (-1)**r + sum((r-j+1)*v*(1 if (r-j)%2 else -1)
                           for j,v in enumerate(absweights))
        assert s > 0
        bound = max(bound,s,sum(absweights))
        mass.append(s)
        tri.append(zsigned)
    size = (bound.bit_length()+8)//8
    bias = 1 << (8*size-1)
    biasvec, packed_H = 0, [1]
    for r,zsigned in enumerate(tri,1):
        # W=sum_{j<r} (-1)^(r-j+1) Z_rj H_j. The column equation
        # and palindromicity give (1-x)H_r=W(x)-x^r W(1/x).
        biasvec = (biasvec << (8*size))+bias
        raw = (biasvec+sum(map(mul,zsigned,packed_H))).to_bytes(r*size,"little")
        W = [int.from_bytes(raw[i:i+size],"little")-bias for i in range(0,len(raw),size)]
        H, acc = [], 0
        for i in range(r):
            acc += W[i]-(W[r-i] if i else 0)
            H.append(acc)
        assert H==H[::-1] and sum(H)==mass[r]
        packed_H.append(int.from_bytes(b"".join(v.to_bytes(size,"little") for v in H),"little"))
        if r>=first:
            g = []
            for k,weights in enumerate(T[r]):
                g.append(H[k]-sum(map(mul,weights,g)))
            yield r,g

def power_rows(values):
    # Interpolate in u=m-1, including a redundant sample of order r.
    # Pack independent t-coefficients into integer lanes. If M bounds
    # the samples, |Delta^h g(0)| <= 2^h M and the absolute coefficient
    # sum of (u)_h is h!, giving a 2^r M bound on unpacked coefficients.
    r, n = len(values)-1, len(values[0])
    size = (max(v.bit_length() for g in values for v in g)+r+10)//8
    vals = [int.from_bytes(b"".join(v.to_bytes(size,"little") for v in g),"little")
            for g in values]
    C = []
    for h in range(r):
        c,rem = divmod(vals[0],factorial(h))
        assert not rem
        C.append(c)
        vals = [b-a for a,b in zip(vals,vals[1:])]
    assert vals==[0]
    P = [C[-1]]
    for h in reversed(range(r-1)):
        P = [C[h]-h*P[0]]+[a-h*b for a,b in zip(P,P[1:])]+[P[-1]]
    bias = 1 << (8*size-1)
    pad = int.from_bytes(bias.to_bytes(size,"little")*n,"little")
    rows = []
    for p in P:
        raw = (p+pad).to_bytes(size*n,"little")
        rows.append([int.from_bytes(raw[i:i+size],"little")-bias for i in range(0,len(raw),size)])
    assert rows[0]==values[0]
    assert [sum(p[k] for p in rows) for k in range(n)]==values[1]
    return rows

def at(p,a,q):
    v,shift = p[-1],0
    for c in reversed(p[:-1]):
        shift += q
        v = (c<<shift)-a*v
    return v

def cuts(rows,bits):
    p,d = rows[0],len(rows[0])-1
    if not all(c>0 for c in p) or not all(f[0]>0 for f in rows):
        return []
    exps = [a.bit_length()-b.bit_length() for a,b in zip(p,p[1:])]
    out,want,b = [(0,0)],-1,1<<bits
    for e in range(min(exps)-2,max(exps)+4):
        for h in range(b):
            a,q = b+h,bits-e
            if q<0:
                a,q = a<<(-q),0
            else:
                k = min(q,(a&-a).bit_length()-1)
                a,q = a>>k,q-k
            if want*at(p,a,q)>0 and all(want*at(f,a,q)>0 for f in reversed(rows[1:])):
                out.append((a,q))
                if len(out)==d+1:
                    return out
                want = -want
    return out

S = {r:[] for r in T}
for h in range(R+1):
    for r,g in kernel_gammas(1+h,max(3,h)):
        S[r].append(g)
        if r==8 and h in (0,2):
            assert g == ([40320,2055688,10985234,7418160] if not h else
                         [24344320,922701048,3919337004,2163921440])
    if h%40==0:
        print("direct kernel: sample",h,"seconds",int(monotonic()-start),flush=True)

miss = []
for r,values in S.items():
    P = power_rows(values)
    d = len(P[0])-1
    assert [sum((1<<j)*p[k] for j,p in enumerate(P)) for k in range(d+1)]==values[2]
    s = cuts(P,4)
    if len(s)!=d+1:
        s = cuts(P,6)
    if len(s)!=d+1:
        miss.append(r)
        # Lack of common cuts is not a counterexample. Check individual
        # orders, using square-free Sturm only on actual candidates.
        for h,g in enumerate(values):
            if h==1 or len(cuts([g],6))==d+1:
                continue
            t = sp.Symbol("t")
            sq = sp.Poly.from_list(g[::-1],t).sqf_list()[1]
            cert = [(p.degree(),e,int(p.count_roots(-sp.oo,0))) for p,e in sq]
            print("candidate rank/order",r,h+1,"sqf Sturm",cert,flush=True)
            if sum(e*n for _,e,n in cert)!=d:
                print("COUNTEREXAMPLE gamma ascending",g,flush=True)
                raise SystemExit
    if r in (8,R) and len(s)==d+1:
        print("all-real-m>=1 certificate rank",r,"gamma degree",d,
              "cuts", [str(Fraction(a,1<<q)) for a,q in (s if r==8 else (s[1],s[-1]))],
              flush=True)
        if r==8:
            print("minimum signed integer coefficient per cut",
                  [min((-1)**i*at(p,a,q) for p in P) for i,(a,q) in enumerate(s)],flush=True)
    if r%16==0:
        print("through rank",r,"uncertified on full ray m>=1",miss,
              "seconds",int(monotonic()-start),flush=True)
```
