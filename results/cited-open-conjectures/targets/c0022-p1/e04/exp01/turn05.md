```python
from collections import Counter, defaultdict
from itertools import product
from math import comb
import numpy as np
import sympy as S

# Catalogue completion on fixed vertex sets: test every distance-relation
# union, including lifts to two copies. An equitable shell quotient of a
# known DR graph computes neighbour counts exactly, not just eigenvalues.
seeds = []
def add(name,b,c,source):
    seeds.append((name,tuple(b),tuple(c),source))

for name,b,c in [
    ("Coxeter",[3,2,2,1],[1,1,1,2]),
    ("Biggs-Smith",[3,2,2,2,1,1,1],[1,1,1,1,1,1,3]),
    ("Foster",[3,2,2,2,2,1,1,1],[1,1,1,1,2,2,2,3]),
    ("dodecahedron",[3,2,1,1,1],[1,1,1,2,3]),
]:
    add(name,b,c,"Biggs, Boshier & Shawe-Taylor, classification of cubic DR graphs")
for name,b,c in [
    ("Wells",[5,4,1,1],[1,1,4,5]),
    ("Conway-Smith",[10,6,4,1],[1,2,6,10]),
    ("Livingstone",[11,10,6,1],[1,1,5,11]),
    ("Hall-Janko near octagon",[10,8,8,2],[1,1,4,5]),
    ("Perkel",[6,5,2],[1,1,3]),
    ("Sylvester",[5,4,2],[1,1,4]),
    ("Ivanov-Ivanov-Faradjev",[7,6,4,4,4,1,1,1],[1,1,1,2,4,4,6,7]),
]:
    add(name,b,c,"BCN, Distance-Regular Graphs; named sporadic graph")
for name,k,mu in [("Petersen",3,1),("Clebsch",5,2),("Hoffman-Singleton",7,1),
                  ("Gewirtz",10,2),("M22 on hexads",16,4),("Higman-Sims",22,6)]:
    add(name,(k,k-1),(1,mu),"named triangle-free strongly regular graph")
for name,b,c in [
    ("Golay perfect code",[23,22,21],[1,2,3]),
    ("truncated Golay",[22,21,20],[1,2,6]),
    ("extended Golay",[24,23,22,21],[1,2,3,24]),
    ("shortened Golay",[22,21,20,3,2,1],[1,2,3,20,21,22]),
    ("doubled truncated Golay",[22,21,20,16,6,2,1],[1,2,6,16,20,21,22]),
    ("doubled Golay",[23,22,21,20,3,2,1],[1,2,3,20,21,22,23]),
]:
    add(name,b,c,"BCN §11.3, binary Golay coset graphs")
for q in (2,3,4,5):
    for d in (3,4,6):
        add(f"incidence {d}-gon({q},{q})",[q+1]+[q]*(d-1),[1]*(d-1)+[q+1],
            "projective plane / symplectic quadrangle / split Cayley hexagon")
        add(f"flags {d}-gon({q},{q})",[2*q]+[q]*(d-1),[1]*(d-1)+[2],
            "line graph of the preceding incidence graph")
for s,t in ((2,4),(4,2),(3,9),(9,3)):
    add(f"GQ({s},{t})",[s*(t+1),s*t],[1,t+1],
        "elliptic quadric Q^-(5,q) or its dual")
for s,t in ((2,8),(8,2),(3,27),(27,3),(4,64),(64,4)):
    add(f"GH({s},{t})",[s*(t+1),s*t,s*t],[1,1,t+1],
        "twisted triality hexagon or its dual")
for s,t in ((2,4),(4,2),(8,64),(64,8)):
    add(f"GO({s},{t})",[s*(t+1),s*t,s*t,s*t],[1,1,1,t+1],
        "Ree-Tits octagon or its dual")

def schemes(b,c):
    k,d=b[0],len(b)
    b,c=b+(0,),(0,)+c
    a=[k-b[i]-c[i] for i in range(d+1)]
    n=d+1
    L=np.diag(a)+np.diag(b[:-1],1)+np.diag(c[1:],-1)
    mats=[np.eye(n,dtype=np.int64),L]
    for i in range(1,d):
        v=L@mats[-1]-a[i]*mats[-1]-b[i-1]*mats[-2]
        assert np.all(v%c[i+1]==0)
        mats.append(v//c[i+1])
    assert np.all(L@mats[-1]-a[d]*mats[-1]-b[d-1]*mats[-2]==0)
    J=sum(mats)
    assert np.all(J==J[0]) and np.all(J>0)
    for M in mats:
        assert M.min()>=0 and np.all(M.sum(1)==M[0].sum())
    return mats,J[0]

def unions(mats):
    sums=[np.zeros_like(mats[0])]
    for M in mats:
        sums += [z+M for z in sums]
    return sums

def bitrows(M):
    return tuple(sum(1<<int(i) for i in np.flatnonzero(row)) for row in M)

def partition(nn):
    allbits=(1<<len(nn))-1
    seen=cur=1
    layers=[]
    while cur:
        layers.append(cur)
        nxt=0
        while cur:
            bit=cur & -cur
            nxt |= nn[bit.bit_length()-1]
            cur ^= bit
        cur=nxt & ~seen
        seen |= cur
    return layers if seen==allbits and len(layers)>=6 else None

def counts(M,layers,sizes):
    d=len(layers)-1
    col=[[i for i in range(len(M)) if mask>>i&1] for mask in layers]
    b,c=[],[]
    for i,I in enumerate(col):
        for j,out in ((i-1,c),(i+1,b)):
            if j<0 or j>d:
                continue
            v=M[np.ix_(I,col[j])].sum(1)
            if np.any(v!=v[0]):
                return None
            out.append(int(v[0]))
    assert len(b)==len(c)==d
    return tuple(b),tuple(c)

seen={}
hits=Counter()
tests=Counter()
for name,b,c,ref in seeds:
    mats,sizes=schemes(b,c)
    n=len(mats)
    within=unions(mats[1:])
    cross=unions(mats)
    wr=[bitrows(M) for M in within]
    cr=[bitrows(M) for M in cross]
    for A in range(1,len(within)):
        tests["one copy"]+=1
        parts=partition(wr[A])
        if parts is not None:
            key=counts(within[A],parts,sizes)
            if key:
                hits["one copy"]+=1
                seen.setdefault(key,(name,"one copy",2*A,0,ref))
    # For rank <=6 use arbitrary within and cross unions. For larger seeds
    # retain all bipartite doubles, with or without the identity matching.
    for A in (range(len(within)) if n<=6 else (0,)):
        for B in range(1,len(cross)):
            tests["two copies"]+=1
            w,r=wr[A],cr[B]
            nn=tuple(u|(v<<n) for u,v in zip(w,r))+tuple(v|(u<<n) for u,v in zip(w,r))
            parts=partition(nn)
            if parts is None: continue
            M=np.block([[within[A],cross[B]],[cross[B],within[A]]])
            key=counts(M,parts,np.tile(sizes,2))
            if key:
                hits["two copies"]+=1
                seen.setdefault(key,(name,"two copies",2*A,B,ref))

x=S.symbols("x")
def P(f): return S.Poly(f,x,domain=S.QQ)
def certify(b,c):
    d,k=len(b),b[0]
    b,c=b+(0,),(0,)+c
    a=[k-b[i]-c[i] for i in range(d+1)]
    p,q=P(0),P(1)
    for i in range(d+1):
        p,q=q,P(x-a[i])*q-(b[i-1]*c[i] if i else 0)*p
    intervals=q.intervals(eps=S.Rational(1,10**12))
    assert len(intervals)==d+1 and intervals[-1]==((k,k),1)
    (lo,hi),m=intervals[-2]
    h=P(x-lo) if lo==hi else next(f for f,_ in q.factor_list()[1] if f.count_roots(lo,hi))
    u=[P(1),P(x/k).rem(h)]
    for i in range(1,d):
        u.append(((P(x-a[i])*u[i]-c[i]*u[i-1]).mul_ground(S.Rational(1,b[i]))).rem(h))
    assert (P(x-a[d])*u[d]-c[d]*u[d-1]).rem(h).is_zero
    def sign(v):
        nonlocal lo,hi
        v=v.rem(h)
        if v.is_zero: return 0
        while True:
            l=r=S.Integer(0)
            for coef in v.all_coeffs():
                corners=(l*lo,l*hi,r*lo,r*hi)
                l,r=min(corners)+coef,max(corners)+coef
            if l>0: return 1
            if r<0: return -1
            lo,hi=h.refine_root(lo,hi,steps=6)
    assert all(sign(u[i]-u[i+1])>0 for i in range(d))
    z=[1-v for v in u]
    def cmp(i,j): return sign(i*i*z[j]-j*j*z[i])
    e=d if cmp(d,d-1)>=0 else d-1
    I=list(range(d//2+1,d-1))
    j=I[0]
    for i in I:
        if cmp(i,j)>0: j=i
    signs=tuple((cmp(i,d-1),cmp(i,d)) for i in I)
    cut=sign(1269*j*j*z[e]-1100*e*e*z[j])
    return e,j,signs,cut

print("Seed constructions",len(seeds),"tests",dict(tests),"DR hits",dict(hits),
      "distinct connected d>=5 arrays",len(seen))
stats=Counter()
for (b,c),label in sorted(seen.items(),key=lambda z:(len(z[0][0]),z[0])):
    e,j,sgn,cut=certify(b,c)
    stats.update(sgn)
    print("d,k",len(b),b[0],"construction",label[:4],"IA",b,c,
          "best interior,endpoint",j,e,"vs Golay ratio",cut,
          "STRICT WITNESS" if any(s==(1,1) for s in sgn) else "")
print("Exact interior signs vs d-1,d (distinct arrays):",dict(stats))
```
