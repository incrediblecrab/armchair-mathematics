```python
from fractions import Fraction
from itertools import combinations
from collections import defaultdict, Counter

rows = {-1: [-4,-1,2,5], 0: [x for x in range(-11,12,2) if x != 1],
        1: [-5,-2,1,4], 2: [-1]}
points = [(x,y) for y,xs in rows.items() for x in xs]
for s in [-6,5,-3,2,-1,0]:
    lines = defaultdict(list)
    for x,y in points:
        lines[x-s*y].append((x,y))
    print("s",s,"nontrivial shadow lines",
          [v for v in lines.values() if len(v)>1])

# Test the isolated x=-1 column, without any restriction on the other fibers.
# Normalize -L=F in [0,l], C=G in [0,k], D={k,2(k+l)}.
# Test every finite slope, encoding a slope w by bit position 6w.
# At w=i+j the F_i G_j term cancels the triple correction exactly if
# the extrapolated apex height 2i+3j is present.
def xorall(xs):
    a=0
    for x in xs: a^=x
    return a

def solve(cols, target):
    basis={}
    for i,v in enumerate(cols):
        b=1<<i
        while v:
            h=v.bit_length()
            if h not in basis:
                basis[h]=v,b
                break
            u,c=basis[h]; v^=u; b^=c
    b=0
    while target:
        h=target.bit_length()
        if h not in basis: return None
        u,c=basis[h]; target^=u; b^=c
    return b,len(cols)-len(basis)

def test(l,k):
    D=(k,2*(k+l))
    # LD slopes cannot tie each other (l < width(D)), and at noninteger
    # thirds cannot tie either other pair type. At noninteger halves CD
    # cannot tie another type; its only possible internal tie is when l=0.
    F=[i for i in range(l+1) if all((e+i)%3==0 for e in D)]
    G=[j for j in range(k+1) if all((e-j)%2==0 for e in D)
       or (l==0 and j in (0,k))]
    if not {0,l}<=set(F) or not {0,k}<=set(G): return 0,None
    ends=lambda A: sorted({A[0],A[-1]})
    FE,GE=ends(F),ends(G)
    FI,GI=[i for i in F if i not in FE],[j for j in G if j not in GE]
    U={i:xorall(1<<(2*(e+i)) for e in D) for i in F}
    V={j:xorall(1<<(3*(e-j)) for e in D) for j in G}
    W={(i,j):(1<<(6*(i+j)) if 2*i+3*j not in D else 0) for i in F for j in G}
    swap=len(FI)>len(GI)
    if swap:
        FE,GE,FI,GI,U,V=GE,FE,GI,FI,V,U
        W={(j,i):v for (i,j),v in W.items()}
    active=list(FE)
    vs={j:V[j]^xorall(W[i,j] for i in active) for j in GE+GI}
    rhs=xorall(U[i] for i in active)^xorall(vs[j] for j in GE)
    total=0; ex=None
    for m in range(1<<len(FI)):
        if m:
            h=(m&-m).bit_length()-1
            i=FI[h]
            for j in GI: vs[j]^=W[i,j]
            rhs^=U[i]^xorall(W[i,j] for j in GE)
        sol=solve([vs[j] for j in GI],rhs)
        if sol is not None:
            b,nullity=sol
            total+=1<<nullity
            if ex is None:
                gray=m^(m>>1)
                f=sorted(FE+[i for h,i in enumerate(FI) if gray>>h&1])
                g=sorted(GE+[j for h,j in enumerate(GI) if b>>h&1])
                if swap: f,g=g,f
                ex=(f,g,D)
                P=[(-1,-i) for i in f]+[(0,j) for j in g]+[(2,e) for e in D]
                ws={Fraction(z2-z,y2-y) for (y,z),(y2,z2) in combinations(P,2) if y!=y2}
                assert all((len(P)-len({z-w*y for y,z in P}))%2==0 for w in ws)
    return total,ex

survivors=[]
for d in range(1,121):
    for l in range(d//2+1):
        k=d-2*l
        n,ex=test(l,k)
        if n: survivors.append((d,l,k,n,ex))
print("local normalized integer doubletons, 1<=width(D)<=120:",
      len(survivors),"width triples,",sum(r[3] for r in survivors),"solutions")
print("first survivors:",survivors[:12])
```
