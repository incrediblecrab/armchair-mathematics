```python
from fractions import Fraction as F
from itertools import combinations, product
from functools import reduce
from math import gcd, lcm, floor
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

# Integer geometry in units of 1/24; a grid pixel has side 3 in these units.
H = [(-24,0,0),(24,0,0),(0,-24,24),(0,24,24),(11,0,16),(0,11,8)]
D = [(1,0,0),(0,1,0),(-1,0,1),(0,1,1)]

def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    x,y,z=a; u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)
def prim(v):
    g=reduce(gcd,v,0)
    if not g: return (0,0,0)
    if next(t for t in v if t)<0: g=-g
    return tuple(t//g for t in v)
def normals(P):
    S=set()
    for a,b,c in combinations(P,3):
        n=prim(cross(sub(b,a),sub(c,a)))
        if any(n):
            h=dot(n,a)
            r=[dot(n,p)-h for p in P]
            if min(r)==0 or max(r)==0: S.add(n)
    return S
def hull2(P):
    P=sorted(set(P))
    def half(S):
        Q=[]
        for p in S:
            while len(Q)>=2:
                a,b=Q[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]): break
                Q.pop()
            Q.append(p)
        return Q
    return half(P)[:-1]+half(reversed(P))[:-1]
def area2(P):
    return abs(sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(P,P[1:]+P[:1])))
NH=normals(H)
N2=[]
for n in sorted(NH):
    levels=[dot(n,p) for p in H]
    k=next(i for i in range(3) if n[i])
    for h in {min(levels),max(levels)}:
        Q=[(p[(k+1)%3],p[(k+2)%3]) for p in H if dot(n,p)==h]
        if len(Q)<3: continue
        a=area2(hull2(Q))
        if a:
            N2.append(tuple(F(a*z,abs(n[k])) for z in n))
def brightness(v): return sum(abs(dot(n,v)) for n in N2)/(4*24**2)
bd=[brightness(d) for d in D]
rays=sorted({prim(cross(a,b)) for a,b in combinations(NH,2)}-{(0,0,0)})
polar=[tuple(F(z)/brightness(v) for z in v) for v in rays]
print("twice facet area vectors (unsigned orientation, scale 24):",N2)
print("directional brightnesses:",bd,"antipodal constraint pairs:",len(polar))

# Strict overlap on all separating axes is equivalent to intersecting interiors.
diffH={prim(sub(a,b)) for a,b in combinations(H,2)}
origins=list(product(range(-8,8),range(-8,8),range(8)))
T=3*np.array(origins,dtype=np.int64)
rows=[]
for e,f in product(range(2),repeat=2):
    Q=[(3*x,3*y,3*t) for x,y,t in product(range(2),repeat=3)
       if e<=x+t<=e+1 and -f<=y-t<=1-f]
    diffQ={prim(sub(a,b)) for a,b in combinations(Q,2)}
    axes=NH|normals(Q)|{prim(cross(a,b)) for a in diffH for b in diffQ}
    axes.discard((0,0,0))
    N=np.array(sorted(axes),dtype=np.int64).T
    h=np.array(H)@N; q=np.array(Q)@N; u=T@N
    mask=((u+q.min(0)<h.max(0)) & (u+q.max(0)>h.min(0))).all(1)
    for idx in np.flatnonzero(mask):
        i,j,k=origins[idx]
        rows.append(((0,j,k),(1,i,k),(2,j,i+k+e),(3,i,j-k-f)))
cols=sorted({c for row in rows for c in row})
ix={c:i for i,c in enumerate(cols)}
ridx=np.array([[ix[c] for c in row] for row in rows])
M=coo_matrix((np.ones(ridx.size),(np.repeat(np.arange(len(rows)),4),ridx.ravel())),
             shape=(len(rows),len(cols))).tocsr()
print("full-dimensional cells:",len(rows),"pixels:",len(cols))

def proj(p):
    x,y,t=p
    return [(y,t),(x,t),(y,x+t),(x,y-t)]
shadows=[hull2([proj(p)[s] for p in H]) for s in range(4)]
def clip(P,k,h,sgn):
    R=[]
    for a,b in zip(P,P[1:]+P[:1]):
        A=sgn*(a[k]-h); B=sgn*(b[k]-h)
        if A>=0: R.append(a)
        if (A<0<B) or (B<0<A):
            R.append(tuple(F(u)+F(A,A-B)*(v-u) for u,v in zip(a,b)))
    return R
def pixel_cost(c):
    s,i,j=c
    P=shadows[s]
    for k,h,sgn in [(0,3*i,1),(0,3*i+3,-1),(1,3*j,1),(1,3*j+3,-1)]:
        P=clip(P,k,h,sgn)
    return F(area2(P),2*24**2)
cost=list(map(pixel_cost,cols))
assert min(cost)>0
assert all(sum(a for a,c in zip(cost,cols) if c[0]==s)==bd[s] for s in range(4))
w=[a/bd[c[0]] for a,c in zip(cost,cols)]
lp=linprog(np.array(w,float),A_ub=-M,b_ub=-np.ones(len(rows)),bounds=(0,None),method="highs")
assert lp.success,lp.message
def certify_dual(y,w):
    den=10**9
    Y=[max(0,floor(t*den)) for t in y]
    load=[0]*len(cols)
    for n,row in zip(Y,ridx):
        for j in row: load[j]+=n
    factor=min([F(1)]+[v*den/q for q,v in zip(load,w) if q])
    return factor*F(sum(Y),den)
lb=certify_dual(-lp.ineqlin.marginals,w)
print("independent-discount fractional-cover LP:",lp.fun)
print("exact certified lower bound:",lb,"above half:",lb>=F(1,2))
print("nonintegral variables:",sum(1e-8<x<1-1e-8 for x in lp.x))
```
