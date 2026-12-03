```python
from fractions import Fraction as F
from math import comb, lcm
from functools import lru_cache
from itertools import combinations

# Five local cuts from turn 4. Verify the orientations and Hall witnesses
# directly, then pack the orientations into 90 bits each for the report.
masks = [
 (25152,25152,25152,6983,1735,1863,25088,4655,3607,24576,4303,4343,887,3512,3512),
 (18432,18432,18432,3847,1479,2503,12815,5647,26119,12343,12391,29136,319,191,1784),
 (25160,25160,25160,24640,3015,5063,25088,5647,3599,24584,4223,4335,863,3504,3504),
 (20368,16384,16384,2951,9158,17095,7183,11782,5670,28742,12350,12598,191,367,3544),
 (7624,7600,20856,5058,6017,6849,7698,15876,30240,28679,28716,28956,0,127,251)]
edges = [(i,j) for i,j in combinations(range(15),2) if i//3 != j//3]
assert len(edges)==90
H=[]
for A in masks:
    bits=sum(((A[i]>>j)&1)<<k for k,(i,j) in enumerate(edges))
    B=[0]*15
    for k,(i,j) in enumerate(edges):
        if not (bits>>k)&1: i,j=j,i
        B[i]|=1<<j
    assert tuple(B)==A
    N=[0]*(1<<15)
    for S in range(1,1<<15):
        b=S&-S
        N[S]=N[S^b]|A[b.bit_length()-1]
    S=min((s for s in range(1,1<<15) if N[s].bit_count()<s.bit_count()),
          key=lambda s:(s.bit_count(),s))
    hist=tuple(sum(abs(row.bit_count()-6)==j for row in A) for j in range(7))
    H.append(hist)
    print("failure",len(H),"bits (lex pairs, little-endian)",f"{bits:023x}",
          "S,N+(S) masks",hex(S),hex(N[S]),"hist",hist)

def conv(p,q):
    b=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): b[i+j]+=x*y
    return b
def rootgen(r):
    ps=[[comb(a,j)*comb(r-a,3-j) for j in range(4)] for a in range(r+1)]
    pp={(a,b):conv(ps[a],ps[b]) for a in range(r+1) for b in range(a,r+1)}
    for a in range(r//2+1):
        for b in range(a,r+1):
            for c in range(max(b,r-a-b),(2*r-a-b)//2+1):
                e=2*r-a-b-c
                q=conv(pp[a,b],pp[c,e])
                h=(q[6],)+tuple(q[6-i]+q[6+i] for i in range(1,7))
                assert sum(h)==comb(r,3)**4
                yield (a,b,c,e),h
roots={r:list(rootgen(r)) for r in range(12,53)}
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def worst(w):
    d=lcm(*(x.denominator for x in w))
    u=tuple(int(x*d) for x in w)
    out={}
    for r,rows in roots.items():
        v,a,h=max((dot(h,u),a,h) for a,h in rows)
        den=comb(r,3)**4
        out[r]=(F(15*v,d*den),a,tuple(F(15*x,den) for x in h))
    r=max(out,key=lambda r:out[r][0])
    return r,out

# Exact simplex with a feasible slack basis. Bland's rule for both ties.
# Solve the dual with one reference root p0 and eliminate its mass:
# maximize 40 sum(lambda); sum h*lambda + sum (p0-p)*mu <= p0
# componentwise, sum(mu)<=1. At optimum the slack reduced costs give
# the primal charge and the increment over p0 dot w.
def lp(I,P):
    h=len(I); n=h+len(P)-1; m=8
    T=[]
    for a in range(7):
        T.append([H[j][a] for j in I]+[P[0][a]-p[a] for p in P[1:]]
                 +[int(a==i) for i in range(m)]+[P[0][a]])
    T.append([0]*h+[1]*(n-h)+[0]*7+[1,1])
    T.append([-40]*h+[0]*(n-h+m+1))
    T=[list(map(F,row)) for row in T]
    basis=list(range(n,n+m))
    pivots=0
    while True:
        j=next((j for j in range(n+m) if T[-1][j]<0),None)
        if j is None: break
        _,_,i=min((T[i][-1]/T[i][j],basis[i],i)
                  for i in range(m) if T[i][j]>0)
        q=T[i][j]; T[i]=[x/q for x in T[i]]
        for k in range(m+1):
            if k!=i and T[k][j]:
                q=T[k][j]; T[k]=[x-q*y for x,y in zip(T[k],T[i])]
        basis[i]=j; pivots+=1
        assert pivots<10000
    w=T[-1][n:n+7]
    lam=[F(0)]*h
    for i,j in enumerate(basis):
        if j<h: lam[j]=T[i][-1]
    M=T[-1][-1]
    assert M==40*sum(lam)==dot(w,P[0])+T[-1][n+7]
    assert all(dot(w,H[j])>=40 for j in I)
    assert all(dot(w,p)<=M for p in P) and min(w)>=0
    return tuple(w),M,lam

# Start with zero failure rows. Separate all 63,358 root rows exactly
# at every iteration; if a verified local failure is subthreshold, add it.
_,dat=worst((F(0),F(0),F(120,39),F(320,39),F(520,39),F(20),F(40)))
P=[dat[52][2]]; I=[]
while True:
    w,M,lam=lp(I,P)
    r,dat=worst(w)
    vmax,a,p=dat[r]
    if vmax>M:
        assert p not in P
        P.append(p)
        print("add root",r,a,"restricted M",M,"violated by",vmax-M)
        continue
    bad=[i for i in range(len(H)) if dot(H[i],w)<40]
    print("exact prefix LP, failure rows",tuple(j+1 for j in I),
          "weights",tuple(map(str,w)),"worst",M,flush=True)
    if not bad: break
    j=min(bad,key=lambda i:(dot(H[i],w),i))
    assert j not in I
    print("add verified failure",j+1,"charge",dot(H[j],w))
    I.append(j)
assert w==tuple(F(x,39) for x in (0,0,120,320,520,780,1560))
assert M==F(33968075,1085773)
assert all(dot(h,w)==40 for h in H)
seed=(0,1,4,11,17,35,34)
assert all(w[i]<=seed[i] for i in range(6))
assert all(seed[i]>=i for i in range(7)) and seed[6]+6==40
print("optimal root",r,a,"failure multipliers in row order",
      tuple(str(lam[I.index(i)]) for i in range(5)))
print("counts",sum(map(len,roots.values())),"root rows",len(P),"in final working LP")
for r in (12,13,20,32,52):
    z=(40-dat[r][0])/40
    good=z*comb(r,3)**5
    print("r",r,"max mean",dat[r][0],"good fraction >=",z,
          "good selections >=", -(-good.numerator//good.denominator))
```
