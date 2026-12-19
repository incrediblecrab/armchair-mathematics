```python
from collections import Counter
from functools import cache
from math import comb
import sympy as sp

t = sp.Symbol("t")

@cache
def op(s,r,H):
    a,b,c=s
    out=Counter()
    def put(i,j,k,m):
        if m and 2*i+j+k <= H:
            out[i,j,k]+=m
    if r==1:
        for i,j,k,m in ((a-1,b+1,c+1,a),(a,b-1,c+1,b),(a+1,b-1,c+1,b),
                        (a,b+1,c-1,c),(a+1,b+1,c-1,c),(a,b+1,c,1)):
            put(i,j,k,m)
    else:
        # Return 2*T2, whereas op(...,1,...) is T1.
        for u,m in op(s,1,H):
            for v,h in op(u,1,H):
                out[v]+=m*h
        for i,j,k,m in (
            (a-1,b+2,c,a),(a,b+2,c,a),(a-1,b,c+2,a),(a,b,c+2,a),
            (a,b,c,b+c),(a+1,b,c,2*(b+c)),(a+2,b,c,b+c),
            (a,b,c+2,b),(a,b+2,c,c),(a,b,c+1,1),(a+1,b,c+1,1),(a,b+2,c,1)
        ):
            put(i,j,k,m)
    return tuple(out.items())

def experiment(d,e,chunk,maxblocks):
    H=2*d+2*e
    Q=(H,H-1)
    # Dominant top-weight polynomials suggest fixed separators for the
    # individual roots of E and O, not merely separators for their sum.
    P=[sp.Poly.from_list([comb(q,b) for b in range(e,q+1,2)][::-1],t)
       for q in Q]
    intervals=sp.intervals(P,strict=True,eps=sp.Rational(1,10000))
    assert len(intervals)==sum(p.degree() for p in P)
    order=tuple(next(iter(m)) for _,m in intervals)
    assert all(i!=j for i,j in zip(order,order[1:]))
    pts=[None]
    for ((_,l),_),((h,_),_) in zip(intervals,intervals[1:]):
        assert l<h
        # Simplest denominator whose open interval contains a rational.
        den=1
        while int(sp.floor(l*den))+1>=h*den:
            den+=1
        pts.append((int(sp.floor(l*den))+1,den))
    pts.append((0,1))
    print("d,parity",d,e,"separators",pts,"interval owners (0=even)",order,flush=True)
    S=[(a,b,c) for a in range(H//2+1)
       for b in range(H-2*a+1) for c in range(H-2*a-b+1)]
    idx={s:i for i,s in enumerate(S)}
    ids=[[i for i,(_,b,_) in enumerate(S) if b%2==ep] for ep in (0,1)]
    maps={r:[tuple((idx[u],m) for u,m in op(s,r,H)) for s in S] for r in (1,2)}
    cols=[(z,pt) for z in range(2) for pt in pts]
    width=len(cols)
    Z=(0,)*width
    A=[list(Z) for _ in S]
    for j,(z,pt) in enumerate(cols):
        f=P[z]
        D=f.degree()
        for b in range(e,Q[z]+1,2):
            k=b//2
            if pt is None:  # signed evaluation of the leading term at -infinity
                v=int(k==D)
            else:
                x,y=pt
                sg=sp.sign(f.eval(sp.Rational(x,y)))
                assert sg
                v=int(sg)*x**k*y**(D-k)
            A[idx[0,b,Q[z]-b]][j]=v
    A=list(map(tuple,A))
    weights=tuple(Q[z]+1 for z,_ in cols)

    def prepend(A,r,ep):
        B=[Z]*len(S)
        for i in ids[ep]:
            v=[0]*width
            for u,m in maps[r][i]:
                h=A[u]
                if h!=Z:
                    for j,q in enumerate(h):
                        v[j]+=m*q
            # One positive scaling per component per step. On its top
            # weight, both block choices now have dominant rate q*(q+1).
            if r==1:
                v=[a*b for a,b in zip(v,weights)]
            B[i]=tuple(v)
        return B

    def minimum(A,B,ep):
        if A is None:
            return B
        for i in ids[ep]:
            A[i]=tuple(min(a,b) for a,b in zip(A[i],B[i]))
        return A

    # At chunk boundaries replace all histories of each prefix parity by
    # their componentwise lower envelope. Nonnegative transfers make this
    # a rigorous bound despite loss of correlations.
    layers={e:A}
    for depth in range(chunk,maxblocks+1,chunk):
        low={}
        def expand(A,ep,n):
            if n==0:
                low[ep]=minimum(low.get(ep),A,ep)
                return
            for r in (1,2):
                new=(ep+r)%2
                expand(prepend(A,r,new),new,n-1)
        for ep,h in layers.items():
            expand(h,ep,chunk)
        layers=low
        negatives=sum(x<0 for ep,h in low.items() for i in ids[ep] for x in h[i])
        anchors=all(min(h[idx[0,ep,1-ep]])>0 for ep,h in low.items())
        empty=0 not in low or min(low[0][idx[0,0,0]])>0
        if depth==chunk or depth%(3*chunk)==0 or negatives==0:
            print("  blocks",depth,"negative lower bounds",negatives,
                  "nonempty anchors strict",anchors,"empty strict",empty,flush=True)
        if negatives==0 and anchors and empty:
            print("UNIFORM CERTIFICATE: all binary words with at least",depth,
                  "blocks, d,parity",d,e,flush=True)
            return
    print("No uniform certificate at this cutoff",flush=True)

for d,e in ((3,0),(3,1),(4,0),(4,1),(5,0),(5,1)):
    experiment(d,e,3,36)
```
