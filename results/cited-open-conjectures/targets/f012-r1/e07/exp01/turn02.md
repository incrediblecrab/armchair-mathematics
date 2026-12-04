```python
from itertools import combinations, product
from collections import Counter
from math import comb
import sympy as S

# Remove all dilations: use P_k = B x Q x R_k, where R_k is the free sum
# of 2k unit hexagons. Certify compatible local vertex orders that g reverses
# on BOTH factors (B x Q and R_k), so their staircase triangulation is invariant.
rim = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
h = [[0,1,2],[4,0,8],[16,32,0]]
eqs = []
for i,j in product(range(3),repeat=2):
    row=[0]*6; row[i]=row[3+j]=1
    eqs.append((row,h[i][j]))
for j in range(3):
    row=[0]*6; row[3+j]=1
    eqs.append((row,0))
feasible=set()
for I in combinations(range(12),6):
    A=S.Matrix([eqs[i][0] for i in I])
    if not A.det(): continue
    z=tuple(A.inv()*S.Matrix([eqs[i][1] for i in I]))
    if min(z[3:])>=0 and all(z[i]+z[3+j]<=h[i][j]
                             for i,j in product(range(3),repeat=2)):
        feasible.add(z)
local={}
for z in feasible:
    tight=[(i,j) for i,j in product(range(3),repeat=2) if z[i]+z[3+j]==h[i][j]]
    for signs in product([-1,1],repeat=3):
        F=tuple(sorted((i,j,s) for i,j in tight
                       for s in ((-1,1) if z[3+j]==0 else (signs[j],))))
        C=S.Matrix([[int(k==i) for k in range(3)]+[s*int(k==j) for k in range(3)]
                    for i,j,s in F])
        if C.rank()<6: continue
        assert len(F)==6
        local[F]=abs(int(C.det()))//2  # difference lattice on Q has index two
assert sum(local.values())==40

def color(v): return 0 if v==-1 else 1+v%2
def base_rank(p):
    v,j,s=p
    return s*(1+3*color(v)+j)
def base_g(p):
    v,j,s=p
    return (-1 if v==-1 else (v+2)%6,j,-s)
base={}
for v in range(6):
    bycolor={color(u):u for u in (-1,v,(v+1)%6)}
    for F,volume in local.items():
        T=tuple(sorted(((bycolor[i],j,s) for i,j,s in F),key=base_rank))
        assert len(set(map(base_rank,T)))==len(T)
        base[T]=volume
assert all(tuple(map(base_g,reversed(T))) in base for T in base)
print("Ordered B x Q simplices, relative volume histogram:",sorted(Counter(base.values()).items()))

def moving_facets(k):
    blocks=list(range(-k,0))+list(range(1,k+1))
    for starts in product(range(6),repeat=2*k):
        T=[]
        for j,r in zip(blocks,starts):
            if j==1: T.append((0,0))
            edge=(r,(r+1)%6)
            T.extend((j,u) for u in (edge if j<0 else reversed(edge)))
        yield tuple(T)
def moving_g(p):
    j,r=p
    return (-j,(r+int(j<0))%6)
R=set(moving_facets(2))
assert all(tuple(map(moving_g,reversed(T))) in R for T in R)
edge_order=set()
for T in R:
    for x,y in combinations(T,2):
        assert (y,x) not in edge_order
        edge_order.add((x,y))
assert all(x*rim[(i+1)%6][1]-y*rim[(i+1)%6][0]==1 for i,(x,y) in enumerate(rim))
print("Ordered unimodular R_2 simplices:",len(R),"product staircase simplices:",
      len(base)*len(R)*comb(13,5))

t=S.symbols("t")
P=lambda z:S.Poly(z,t,domain=S.ZZ)
def LQ(m):
    return (m+1)*(2*m*m+4*m+3)//3
def calc(k):
    # The hexagon norm max(|x|,|y|,|x-y|) has exactly 6n points of norm n>0.
    # In a free sum the norms add.
    numerator=P(1+4*t+t*t)**(2*k)
    d=5+4*k
    N=d+12
    Rcount=[sum(int(numerator.nth(i))*comb(m-i+4*k,4*k)
                for i in range(min(m,4*k)+1)) for m in range(N+1)]
    H={}
    counts={}
    for q,e in zip((1,2,3,4,6,12),(0,6,4,3,2,1)):
        f=P(1-t if q==1 else S.cyclotomic_poly(q,t))
        D=(P(1-t)*P((1-t)**2 if e%3==0 else 1+t+t*t)
           *P((1-t)**3 if e%2==0 else (1+t)**3)*f**(4*k//f.degree()))
        L=[(3*m*m+3*m+1 if e%3==0 else 1)
           *(LQ(m) if e%2==0 else int(m%2==0))
           *(Rcount[m] if q==1 else 1) for m in range(N+1)]
        counts[q]=L[:4]
        dc=[int(D.nth(i)) for i in range(D.degree()+1)]
        values=[sum(dc[i]*L[m-i] for i in range(min(m,D.degree())+1)) for m in range(N+1)]
        assert not any(values[d+1:])
        H[q]=P(sum(v*t**i for i,v in enumerate(values[:d+1])))
    assert H[4]==P(1+16*t**2+7*t**4)*P(1+t**2)**(2*k)
    assert H[12]==P(1+t+t*t)*P(1+t)**2*P(1-t*t+t**4)**k
    assert H[1].eval(1)==comb(d,5)*240*6**(2*k)
    pooled=H[4]+2*H[12]
    assert pooled.nth(3)==6*(1-k)
    group=sum((int(S.totient(q))*p for q,p in H.items()),P(0))
    assert all(v%12==0 for v in group.all_coeffs())
    missing=[i for i in range(d+1) if H[1].nth(i)>0 and group.nth(i)==0]
    print("k, dimension, pooled cubic, missing supported degrees:",k,d,int(pooled.nth(3)),missing)
    if k==2:
        print("Fixed counts m=0..3:",counts)
        for i in range(d+1):
            if pooled.nth(i)<0:
                print("degree",i,"six order traces",[int(p.nth(i)) for p in H.values()],
                      "group sum",int(group.nth(i)),"multiplicity",int(group.nth(i))//12)
        print("All multiplicities:",[int(group.nth(i))//12 for i in range(d+1)])
for k in range(1,7): calc(k)
```
