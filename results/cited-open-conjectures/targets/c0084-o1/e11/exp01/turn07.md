```python
from itertools import combinations
from functools import reduce, lru_cache
from collections import Counter
from math import gcd
from fractions import Fraction
import hashlib

# Construct the exact homogeneous fan for ALL twelve signed fiber endpoints.
# Coordinates are the actual dominant translation coordinates of top and
# bottom, before subtracting chamber offsets: (a,b,c,d). In particular
# all possible interval pairs lie in K by spherical dominance.
ns=((-3,-2),(-3,-1),(-2,-1),(-1,-1),(-1,0),(0,-1),
    (0,1),(1,0),(1,1),(2,1),(3,1),(3,2))
Ds=tuple(zip((3,3,2,2,2,3,3,2,2,2,3,3),(2,2,1,1,1,2,2,1,1,1,2,2)))
vs=((2,-3),(1,-2),(1,-1),(1,-3),(1,0),(0,1))
K=((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(2,1,-2,-1),(3,2,-3,-2))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def prim(a):
    g=reduce(gcd,a,0)
    return tuple(x//g for x in a) if g else tuple(a)
def minus(a,b): return tuple(x-y for x,y in zip(a,b))
def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def cross(a,b,c):
    return prim(tuple((-1)**i*det3(*(s[:i]+s[i+1:] for s in (a,b,c))) for i in range(4)))
def rays(H):
    R=set()
    for a,b,c in combinations(H,3):
        v=cross(a,b,c)
        if not any(v): continue
        signs=[dot(h,v) for h in H]
        if min(signs)>=0: R.add(v)
        if max(signs)<=0: R.add(tuple(-x for x in v))
    return tuple(sorted(R))
def trim(H,R):
    # A supporting inequality is a facet iff its incident rays span rank 3.
    return tuple(h for h in set(H) if any(any(cross(*vs)) for vs in
                 combinations([r for r in R if dot(r,h)==0],3)))
@lru_cache(None)
def cut(H,R,h):
    val=[dot(r,h) for r in R]
    if min(val)>=0: return H,R
    if max(val)<=0: return None
    rr={r for r,v in zip(R,val) if v>=0}
    act=[set(a for a in H if dot(a,r)==0) for r in R]
    for i,vi in enumerate(val):
        if vi<=0: continue
        for j,vj in enumerate(val):
            if vj>=0 or len(act[i]&act[j])<2: continue
            rr.add(prim(tuple(vi*y-vj*x for x,y in zip(R[i],R[j]))))
    rr=tuple(sorted(rr)); hh=tuple(sorted(trim(H+(h,),rr)))
    return hh,rr

# Each P[j] is a set of linear forms equal to 6 * an upper endpoint
# candidate in signed direction j. Their minimum is the endpoint.
P=[]
for v in vs:
    for s in (1,-1):
        cand=[]
        for n,(a,b) in zip(ns,Ds):
            den=s*dot(n,v)
            if den<=0: continue
            assert 6%den==0
            cand.append(tuple((6//den)*x for x in (a,b,-n[0],-n[1])))
        P.append(tuple(sorted(set(cand))))
cells=[(tuple(sorted(K)),rays(K),())]
for opts in P:
    out=[]
    for H,R,wins in cells:
        for q in opts:
            C=(H,R)
            for p in opts:
                if p!=q:
                    C=cut(*C,prim(minus(p,q)))
                    if C is None: break
            if C is not None: out.append((*C,wins+(q,)))
    cells=out
    print("full-dimensional cells after endpoint",len(cells[0][2]),":",len(cells),flush=True)

# The six fiber counts are not all automatically active: a failed parallel
# facet constraint can remove an entire direction on a boundary stratum.
# Record homogeneous behavior both with and without that fiber when allowed.
rr=sorted({r for H,R,Q in cells for r in R})
def Q6(v):
    return sum(min(dot(p,v) for p in terms) for terms in P)-60*v[0]-36*v[1]
def lost(v):
    a,b,c,d=v; losses=[]
    for i,u in enumerate(vs):
        if any(dot(n,u)==0 and A*a+B*b==dot(n,(c,d)) for n,(A,B) in zip(ns,Ds)):
            losses.append((i,sum(min(dot(p,v) for p in terms) for terms in P[2*i:2*i+2])))
    return tuple((i,Fraction(z,6)) for i,z in losses if z>0)
for H,R,Q in cells:
    assert rays(H)==R
    assert all(min(dot(p,r) for p in opts)==dot(q,r) for opts,q in zip(P,Q) for r in R)
    assert all(Q6(r)>=0 for r in R)
print("rays (a,b,c,d), homogeneous defect, removable parallel-fiber lengths:")
for r in rr: print(r,Fraction(Q6(r),6),lost(r))
print("rays per cell:",dict(Counter(len(R) for H,R,Q in cells)))
print("6*homogeneous defect forms:",dict(Counter(
    minus(tuple(map(sum,zip(*Q))),(60,36,0,0)) for H,R,Q in cells)))

# Triangulate each slice polytope by pulling the lexicographically first
# vertex, then pulling the first vertex in each polygon facet not incident
# to it. This introduces no extra rays. The determinant gives the number
# of lattice residue classes in the fundamental parallelepiped.
def simplices(H,R):
    v=R[0]; out=[]
    for h in H:
        if not dot(h,v): continue
        face=[r for r in R if not dot(r,h)]; u=face[0]
        for j in H:
            if j==h or not dot(j,u): continue
            edge=[r for r in face if not dot(r,j)]
            if len(edge)==2: out.append((v,u,*edge))
    return sorted(set(tuple(sorted(t)) for t in out))
def det(T):
    a,b,c,d=T
    return sum((-1)**i*x*det3(*(s[:i]+s[i+1:] for s in (b,c,d))) for i,x in enumerate(a))
ss=set(t for H,R,Q in cells for t in simplices(H,R))
dh=Counter(abs(det(t)) for t in ss)
assert 0 not in dh
print("simplicial cones, determinant histogram, total lattice residues:",
      len(ss),dict(sorted(dh.items())),sum(k*v for k,v in dh.items()))
print("triangulation SHA256:",hashlib.sha256(repr(sorted(ss)).encode()).hexdigest())

# Quantify the largest state-dependent perturbations of the support numbers.
# This bounds how far a losing facet can compete as we go out along a fan ray.
I=(1,0,0,1); A=(-1,0,3,1); B=(1,1,0,-1); O=(1,0,-3,-1)
def mv(H,u):
    a,b,c,d=H; x,y=u
    return a*x+b*y,c*x+d*y
def mm(H,K):
    a,b,c,d=H; e,f,g,h=K
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
F=[I]
for H in F:
    for G in (A,B):
        M=mm(H,G)
        if M not in F: F.append(M)
fi={H:i for i,H in enumerate(F)}
mt=[[fi[mm(H,G)] for G in F] for H in F]
gen=((0,1,fi[O]),(0,0,fi[A]),(0,0,fi[B]))
def step(u,s):
    x,y,h=u; X,Y,j=gen[s]; c,d=mv(F[h],(X,Y))
    return x+c,y+d,mt[h][j]
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
def leng(u):
    x,y,h=u; C,D=mv(F[h],(1,1))
    return sum(abs(k*x+l*y+(k*C+l*D)//12) for k,l in roots)
@lru_cache(None)
def supp(w):
    if w==(0,0,0): return ((0,)*12,)+(None,)*11
    s=next(s for s in range(3) if leng(step(w,s))<leng(w))
    old=supp(step(w,s)); G=gen[s]; out=[]
    for h in range(12):
        k=mt[h][G[2]]; X,Y=mv(F[k],G[:2]); u,v=old[h],old[k]
        if v is not None: v=tuple(t+i*X+j*Y for (i,j),t in zip(ns,v))
        out.append(v if u is None else u if v is None else tuple(map(max,u,v)))
    return tuple(out)
off=Counter(); absent=Counter(); perchart=Counter()
for p in range(12):
    for h in range(12):
        C,D=mv(F[h],(1,1))
        for i in range(3):
            for j in range(3):
                a=i+int(C<0); b=j+int(D<0)
                w=(*mv(F[p],(a,b)),mt[p][h])
                T=supp(w); absent[i,j]+=sum(t is None for t in T)
                for t in T:
                    if t is not None:
                        off.update(x-A*a-B*b for x,(A,B) in zip(t,Ds))
                perchart[i,j]+=1
print("offsets from orbit of actual dominant translation:",dict(sorted(off.items())))
print("absent residue counts per top cell:",dict(sorted(absent.items())))
```
