```python
from itertools import combinations
from functools import reduce
from collections import Counter
from math import gcd
import sympy as sp

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def prim(v):
    g=reduce(gcd,v)
    if not g:return (0,0,0)
    if next(x for x in v if x)<0:g=-g
    return tuple(x//g for x in v)

# Replay the seven non-real charts and identify concrete obstructing determinants.
bad=[
("2","422","046 156 147 057","014523678",2),
("21","32111","035 136 256 237 157 067","013425678",2),
("25","2222","024 035 126 346 137 257","012346857",1),
("26","2222","024 035 126 346 147 257","012346857",1),
("28","2222","024 135 036 256 127 057","012348567",1),
("33","221111","024 035 145 126 346 257 067","012345678",1),
("38","11111111","012 034 135 246 056 147 257 367","013624578",3)]
def chart_cert(idx,sz,ts,order,d):
    L=[]; k=0
    for n in map(int,sz):
        L.append(set(range(k,k+n))|{8});k+=n
    L += [set(map(int,s)) for s in ts.split()]
    O=list(map(int,order))
    P=dict(zip(O,[(1,0,0),(0,1,0),(0,0,1),(1,1,1)]))
    vs=sp.symbols('t u v')[:d];j=0
    def nm(v):
        g=reduce(sp.gcd,v)
        assert g!=0
        return tuple(sp.cancel(x/g) for x in v)
    for i in O[4:]:
        F=[]
        for l in L:
            V=[P[a] for a in P if a in l]
            if i in l and len(V)>=2:F.append((nm(cross(*V[:2])),*V[:2]))
        if len(F)>=2:p=nm(cross(F[0][0],F[1][0]))
        elif F:p=tuple(x+vs[j]*y for x,y in zip(*F[0][1:]));j+=1
        else:p=(vs[j],vs[j+1],1);j+=2
        P[i]=p
    E=[];N={}
    for I in combinations(range(9),3):
        v=sp.factor(dot(cross(P[I[0]],P[I[1]]),P[I[2]]))
        eq=any(set(I)<=l for l in L)
        if eq and v!=0:E.append((I,v))
        if not eq:
            if v==0:
                print(idx,"required nonzero but identically zero:",I)
                return
            for f,_ in sp.factor_list(v)[1]:N.setdefault(f,I)
    for I,v in E:
        fs=[f for f,k in sp.factor_list(v)[1]]
        print(idx,"requires",I,v,"=0; forbidden factors and nonzero witnesses",
              [(str(f),N[f]) for f in fs if f in N])
for row in bad:chart_cert(*row)

# Positive control in the same 12-secant stratum: make all single owners lie on qp.
T=(0,1,3,7,15,31)
p=(1,0,0)
R=[(t,1,0) for t in T]+[(0,0,1),(1,0,1)]
U=sorted(set(T)|{t+1 for t in T})
B=[(u,1,1) for u in U]
A=[p]+R+B; n=len(A)
def det(a,b,c):return dot(cross(a,b),c)
assert n==20
lines=sorted({prim(cross(a,b)) for a,b in combinations(A,2)})
profile=Counter()
owner=Counter()
for L in lines:
    s,r,b=[sum(dot(a,L)==0 for a in block) for block in ([p],R,B)]
    assert 1 in (s,r,b)
    profile[s,r,b]+=1
    if not s and r>=2:
        assert b==1
        owner.update([U[next(i for i,a in enumerate(B) if not dot(a,L))]])
assert all(det(p,r,b)!=0 for r in R for b in B)
print("control owners (blue x-coordinate -> off-p red secants)",sorted(owner.items()))
print("control flats by (p,red,blue)",sorted(profile.items()),"positive-rank flats",n+len(lines)+1)

# Obtain all topes adjacent to every oriented projective vertex using integer perturbations.
def mask(x):
    d=[dot(x,a) for a in A]
    assert all(d)
    return sum((v>0)<<i for i,v in enumerate(d))
witness={}
for v in lines:
    for a in A:
        if dot(v,a):continue
        u=cross(v,a)
        for t in (-1,1):
            for e in (-1,1):
                K=1+max(abs(dot(a,b)) for b in A)
                d=tuple(t*K*x+e*y for x,y in zip(u,a))
                J=1+max(abs(dot(d,b)) for b in A)
                for f in (-1,1):
                    x=tuple(f*J*y+z for y,z in zip(v,d))
                    witness[mask(x)]=x
topes=set(witness)
assert len(topes)==2+2*sum((sum(k)-1)*v for k,v in profile.items())
full=(1<<n)-1
target=[int(v) for v in sp.Poly((1+sp.Symbol('t'))*sum(sp.Symbol('t')**k for k in range(9))*
                                  sum(sp.Symbol('t')**k for k in range(12)),sp.Symbol('t')).all_coeffs()[::-1]]
counts=Counter(); good=[]
for base in sorted(topes):
    D=sorted((base^x for x in topes),key=lambda x:(x.bit_count(),x))
    h=Counter(x.bit_count() for x in D)
    counts['all']+=1
    if h[1]==3:counts['three-wall']+=1
    if any(h[k]!=v for k,v in enumerate(target)):continue
    counts['match']+=1
    # In a finite poset a join exists iff the intersection of all common
    # upper masks is itself a region mask.
    ds=set(D); unions={x|y for x,y in combinations(D,2)}-ds
    if all(reduce(int.__and__,(v for v in D if v&u==u),full) in ds for u in unions):
        counts['both']+=1;good.append(base)
print("control base counts",dict(counts),"target",target)
for x in [(1,y,z) for y in range(-9,10) for z in range(-9,10)]:
    if all(dot(x,a) for a in A) and mask(x) in good:
        print("control explicit common base",x);break
stats="""29 29 5137;30 30 4850;26 24 3270;26 26 3634;26 23 3291;27 27 4152;21 21 2890;23 23 3306;21 18 2181;22 22 3222;23 22 3143;22 21 3060;23 20 2807;23 23 3649;23 22 3320;24 20 3159;23 23 3672;23 23 3541;24 21 3371;24 24 3168;20 17 2210;20 18 2580;19 16 2141;20 19 2666;20 19 3344;20 19 2949;21 20 3193;21 20 3854"""
print("one-parameter totals (disjoint anchors,admissible anchors,factor tests)",
      tuple(map(sum,zip(*(map(int,r.split()) for r in stats.split(';'))))))
```
