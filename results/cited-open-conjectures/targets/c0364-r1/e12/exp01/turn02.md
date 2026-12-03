```python
from pathlib import Path
from itertools import product
from collections import Counter
import sys

work = Path("/tmp/lr8_row2_ivkh17f5")
sys.path.insert(0, str(work))
from core import horn, cost, parts

H6,H7,H8 = map(horn,(6,7,8))
def unit(i): return tuple(int(i==j) for j in range(25))
def add(*xs): return tuple(map(sum,zip(*xs)))
def neg(x): return tuple(-v for v in x)
L,U,V = [tuple(unit(i+t) for i in range(8)) for t in (0,8,16)]
one,zero = unit(24),(0,)*25
P = (L,U,V)
C = (L[1:],U[:1]+U[2:],(add(V[0],neg(one)),)+V[2:])
W = add(L[0],U[1],neg(V[1]))
gap = add(V[0],neg(V[1]))
def slack(B,h):
    I,J,K=h
    return add(*(B[0][i] for i in I),*(B[1][j] for j in J),
               *(neg(B[2][k]) for k in K))
def trace(B): return slack(B,(tuple(range(len(B[0]))),)*3)
assert trace(C)==add(trace(P),neg(W),one)

bounds=Counter()
tight=[]
for h in sorted(H7):
    I,J,K=h
    a,b=int(0 in J),int(0 in K)
    assert a>=b
    lift=lambda T:tuple(i+int(i!=0) for i in T)
    h8=((0,)+tuple(i+1 for i in I),tuple(sorted((1,)+lift(J))),
        tuple(sorted((0 if a>b else 1,)+lift(K))))
    assert h8 in H8
    assert slack(P,h8)==add(slack(C,h),W,neg(one) if b else zero,
                            neg(gap) if a>b else zero)
    lb=(2 if len(I)+1<=6 else 1)-1+b+int(a>b)
    bounds[len(I),lb]+=1
    if lb==0: tight.append((h,h8))
assert len(tight)==1
h,h8=tight[0]
D=add(V[0],neg(L[7]),neg(U[0]))
# Complementary slacks use the trace equation, separately in each rank.
assert add(slack(C,h),one)==add(trace(C),D)
assert slack(P,h8)==add(trace(P),D)
print("Child slack lower bounds (rank,bound):",sorted(bounds.items()))
print("Only possible tight child:",h,"parent:",h8,"equation: nu1-lambda8-mu1=1")
for I,J,K in H6:
    assert (I,tuple(j+1 for j in J),tuple(k+1 for k in K)) in H7

def comp(T): return tuple(i for i in range(8) if i not in T)
for I,J,K in H8:
    Jnew=(comp(tuple(7-i for i in I)),comp(K),comp(J))
    assert Jnew in H8
    dual=(tuple(neg(l) for l in L[::-1]),V,U)
    assert slack(dual,Jnew)==add(slack(P,(I,J,K)),neg(trace(P)))
assert add(dual[0][0],dual[1][0],neg(dual[2][0]))==D
print("Exceptional tie maps to prior positive-input-gap delta1=1 exclusion;",
      "all",len(H8),"dual slack identities checked modulo trace.")

patterns=[parts(g) for g in product((0,1),repeat=7)]
ls=Counter((cost(p),cost(p[1:])) for p in patterns if p[0]>p[1] and cost(p)<=9)
us=Counter((cost(p),cost(p[:1]+p[2:]),p[0]>p[1],p[1]>p[2])
           for p in patterns if cost(p)<=9)
vs=Counter((cost(p),cost((p[0]+extra-1,)+p[2:]))
           for p in patterns if p[0]>p[1] and cost(p)<=9 for extra in (0,1))
dims=Counter()
d2=Counter()
for ((x,X),nx),((y,Y,g1,g2),ny),((z,Z),nz) in product(ls.items(),us.items(),vs.items()):
    if x+y+z>13: continue
    d=15-X-Y-Z
    dims[d]+=nx*ny*nz
    assert d>=2
    if d==2:
        d2[g1,g2]+=nx*ny*nz
        assert g1 and g2
print("Strict-child dimension lower bounds, support cells before feasibility:",sorted(dims.items()))
print("At bound 2, (mu1>mu2,mu2>mu3):",d2)

# A tableau from the all-twos-in-row-2 branch has exactly delta2
# lower-row ones. For each distinct row p containing one, slide the
# rightmost such one to a two, changing the leftmost row-2 two to a one.
lower_ones=add(U[0],neg(add(V[0],neg(L[0]))),neg(add(L[0],neg(L[1]),neg(one))))
delta2=slack(P,((0,1),)*3)
assert lower_ones==add(delta2,one,neg(W))
assert ((0,1),)*3 in H8
print("Lower ones in every merged-branch tableau = delta2 >= 2.")

# Check every inequality that can lose slack under the slide. Row-count
# coordinates are zero based. Entries not present in the triangle are 0.
for p in range(2,8):
    A=[[0]*8 for _ in range(8)]
    A[1][:2]=[1,-1]
    A[p][:2]=[-1,1]
    assert all(map(lambda r:sum(r)==0,A)) and all(sum(c)==0 for c in zip(*A))
    losses={}
    for i in range(8):
        for j in range(8):
            f=A[i][j]
            if f<0: losses["entry",i,j]=f
            if i:
                f=sum(A[i-1][:j])-sum(A[i][:j+1])
                if f<0: losses["column",i,j]=f
            if j:
                f=sum(A[k][j-1] for k in range(i))-sum(A[k][j] for k in range(i+1))
                if f<0: losses["ballot",i,j]=f
    expected={("entry",1,1),("entry",p,0),("column",1,0)}
    if p<7: expected.add(("column",p+1,1))
    expected.update(("ballot",i,2) for i in range(2,p+1))
    assert losses==dict.fromkeys(expected,-1)
    # Old slacks respectively: mu2, selected a[p,0], 1;
    # C(p+1,1)=C(p+1,0)+a[p,0] because there are no lower twos;
    # B(i,2)>=mu2-mu3. Each is at least 1 when mu2>mu3.
print("All six delayed-row slides preserve every LR inequality when mu2>mu3.")
print("Images for fixed p are injective by reversing the two substitutions;",
      "different p have the unique lower two in different rows.")
print("Thus sum of delayed-row counts >= merged count on every bound-2 cell,",
      "without presuming an integer hive in the relative interior.")
```
