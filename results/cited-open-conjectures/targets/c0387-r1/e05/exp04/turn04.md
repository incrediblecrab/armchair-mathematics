```python
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb
import sympy as sp

t = sp.symbols("t")
types = [(m,s) for m in range(1,8) for s in range(1+int(m in (3,6,7)))]
def lab(T): return str(T[0])+("s" if T[1] else "")
R = [(1,0),(1,-1),(0,-1),(-1,0),(-1,1),(0,1)]  # local cost rays
Y = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]  # inner terminal normals
I = [3,5,1]  # y_i+y_{i+1} are the three remaining nonzero terminal normals
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def dot(x,y): return x[0]*y[0]+x[1]*y[1]
def det(x,y): return x[0]*y[1]-x[1]*y[0]
outer = [add(Y[i],Y[(i+1)%6]) for i in I]
pins = [(0,0)]+Y+outer
assert set(pins)=={(a,b) for a in range(-2,2) for b in range(-1,a+2)}
hexagon = [(c,f) for c,f in product(range(-1,2),repeat=2) if abs(c-f)<=1]
def fiber(T,y):
    (m,s),(a,b)=T,y
    return [(c,f) for c,f in hexagon if (not m&1 or b-c<=1)
            and (not m&2 or (f if s else c)-a<=1)
            and (not m&4 or max(c-b,a-c)<=1)]

def vertices(D):
    W=[]
    for i,y in enumerate(Y):
        z=Y[(i+1)%6]
        assert det(y,z)==1
        w=(D[y]*z[1]-D[z]*y[1], y[0]*D[z]-z[0]*D[y])
        assert all(dot(w,v)<=D[v] for v in Y)
        W.append(w)
    return W
def twice_area(W):
    a=sum(det(w,W[(i+1)%6]) for i,w in enumerate(W))
    assert a>=0
    return a
def mixed(P,Q):
    twice=twice_area([add(x,y) for x,y in zip(P,Q)])-twice_area(P)-twice_area(Q)
    assert twice>=0 and twice%2==0
    return twice//2

@lru_cache(None)
def outer_gamma(cost):
    v=[t**b/(1-t**b) for b in cost]
    num=sp.Poly(sp.cancel((1-t)**2*(1+sum(v)+sum(z*v[i-1] for i,z in enumerate(v)))),t)
    c=int(num.nth(1))-2
    assert num.as_expr()==sp.expand((1+t)**2+c*t)
    return c

def direct_one(T):
    m,s=T
    arcs={(0,1),(1,2),(2,0),*permutations((0,3,4),2)}
    if m&1: arcs.add((3,2))
    if m&2: arcs.add((1,4 if s else 3))
    if m&4: arcs.update(((2,3),(3,1)))
    e=[0,1,16,256,4096]
    V={0}|{e[v]-e[u] for u,v in arcs}
    L1,L2=len(V),len({x+y for x in V for y in V})
    h1,h2=L1-5,L2-5*L1+10
    return h1-4,h2-6-2*(h1-4)

Psum,B,A,F={},{},{},{}
for T in types:
    D=[{} for _ in R]
    for y in pins:
        S=fiber(T,y)
        supports=[max(dot(v,z) for z in S) for v in R]
        for j,v in enumerate(R):
            # A common maximizer proves linearity on the whole local cone.
            assert any(dot(v,z)==supports[j] and dot(R[j-1],z)==supports[j-1] for z in S)
            D[j][y]=1-supports[j]
    corners=[vertices(row) for row in D]
    Psum[T]=[tuple(map(sum,zip(*ws))) for ws in zip(*corners)]
    cost=[[1+row[v]-row[Y[i]]-row[Y[(i+1)%6]] for row in D]
          for v,i in zip(outer,I)]
    assert min(min(b) for b in cost)>=1
    B[T]=tuple(outer_gamma(tuple(b)) for b in cost)
    g1,g2=direct_one(T)
    # The untrimmed central term for one block is E^2, E=1+2u.
    # Subtracting the three corner series costs u*sum(1+B_j*u).
    A[T],F[T]=g1+3-4,g2+sum(B[T])-4
    print(lab(T),"outer slopes",B[T],"single u,u^2",(A[T],F[T]),
          "summed local polygon area x2",twice_area(Psum[T]))

C={(x,y):mixed(Psum[x],Psum[y]) for x,y in combinations_with_replacement(types,2)}
print("mixed-area pair constants",dict(sorted(Counter(C.values()).items())))
# Compute full formula (not just the top) through n=6. Coefficients
# of the outer products can be cached by their counts of slopes 1,2.
@lru_cache(None)
def outer_coeff(one,two,i):
    return sum(comb(one,k)*comb(two,i-k)*2**(i-k)
               for k in range(max(0,i-two),min(one,i)+1))
def E(n,i):
    return comb(n,i)*2**i if 0<=i<=n else 0
for n in range(2,7):
    neg=[]; zeros=0; ranges=[[10**30,-10**30] for _ in range(n+1)]
    for T in combinations_with_replacement(types,n):
        a,b=sum(A[x] for x in T),sum(F[x] for x in T)
        c=sum(C[x,y] for j,y in enumerate(T) for x in T[:j])
        bc=[(z.count(1),z.count(2)) for z in zip(*(B[x] for x in T))]
        g=tuple(E(n+1,i)+a*E(n-1,i-1)+b*E(n-1,i-2)+c*E(n-2,i-2)
                -sum(outer_coeff(f,h,i-1) for f,h in bc) for i in range(1,n+2))
        x=sum(bool(m&1) for m,s in T)
        v=sum(F[q] for q in T)
        y=sum(bool(m&2) for m,s in T)-v
        top=2**n*(1-(x==0))-(2**(n-v) if y==0 else 0)+v*2**(n-1)
        assert g[-1]==top and min(g[:-1])>0
        if min(g)<0: neg.append((tuple(map(lab,T)),g))
        zeros+=min(g)==0
        for r,z in zip(ranges,g): r[0],r[1]=min(r[0],z),max(r[1],z)
    assert len(neg)==1 and zeros==(n+2)*(n+1)-1
    print("n",n,"classes",comb(n+9,9),"zeros",zeros,"negative",neg,"ranges",ranges)
```
