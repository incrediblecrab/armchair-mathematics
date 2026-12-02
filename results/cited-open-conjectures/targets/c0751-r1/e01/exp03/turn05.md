```python
from itertools import combinations, product
from collections import defaultdict, Counter
from fractions import Fraction
from functools import reduce
from math import gcd
from scipy.optimize import linprog

S14=[(-5,-5),(5,-5),(-1,-2),(1,-2),(-2,-1),(-1,-1),(2,-1),
     (-2,1),(-1,1),(2,1),(-1,2),(1,2),(-5,5),(5,5)]
S16=S14+[(-3,-3),(3,3)]
S18=S16+[(-3,3),(3,-3)]
A1=([(3*i-1,-1) for i in range(-1,3)]
    +[(2*i-1,0) for i in range(-5,7) if i!=1]
    +[(3*i+1,1) for i in range(-2,2)]+[(-1,2)])

def scale(k,a): return tuple(k*x for x in a)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def prim(a):
    g=reduce(gcd,a,0)
    if not g:return a
    if next(x for x in a if x)<0:g=-g
    return tuple(x//g for x in a)
class Rows:
    def __init__(self,src=()):
        self.b={}
        for r in src:self.put(r)
    def rem(self,r):
        for p,t in sorted(self.b.items()):
            if r[p]: r=prim(sub(scale(t[p],r),scale(r[p],t)))
        return r
    def has(self,r):return not any(self.rem(r))
    def put(self,r):
        r=prim(self.rem(r))
        if not any(r):return False
        p=next(i for i,x in enumerate(r) if x)
        self.b[p]=r
        return True

def structural(label,P):
    N=len(P)
    E=[tuple(int(i==j) for j in range(2*N)) for i in range(2*N)]
    F,G=E[:N],E[N:] # F_i=sum X^z over the height set, G_i=F_i(X^-1)
    def star(r):return r[N:]+r[:N]
    T=defaultdict(list)
    for i,j in combinations(range(N),2):
        a,b=P[j][0]-P[i][0],P[j][1]-P[i][1]
        if (a,b)<(0,0):i,j,a,b=j,i,-a,-b
        g=gcd(a,b)
        T[a//g,b//g].append((i,j,g))
    # Work in the torsion-free multiplicative group of the fraction field
    # of F_2[R]. Rows give products equal to one, NOT additive relations.
    # D_2(F)=F^2 in characteristic two. Thus a pair of span g and one
    # of span h can be compared by integer row operations if g/h is dyadic
    # (a power of two). No assumption on phases, gaps or heights here.
    B=Rows()
    def oddpart(g): return g//(g&-g)
    def equation(p,q):
        r,g=p; t,h=q
        if oddpart(g)!=oddpart(h):return None
        return sub(scale(h,r),scale(g,t))
    ordinary={}
    for v,t in T.items():
        if len({s for i,j,g in t for s in (i,j)})==2*len(t):
            ordinary[v]=[(add(G[i],F[j]),g) for i,j,g in t]
    killed=set(); steps=[]
    while True:
        old=len(B.b)
        for v,terms in ordinary.items():
            left=[]
            for p in terms:
                for k,q in enumerate(left):
                    r=equation(p,q)
                    if r is not None and B.has(r):
                        left.pop(k); break
                else:left.append(p)
            if len(left)==2:
                r=equation(*left)
                if r is not None and B.put(r):
                    B.put(star(r)); steps.append((v,len(terms)))
        # Width is a homomorphism: max exponent minus min exponent.
        # All actual track widths are nonnegative. Only use an LP result
        # after verifying its dual certificate with exact rationals.
        W=Rows(tuple(x+y for x,y in zip(r[:N],r[N:])) for r in B.b.values())
        wrows=list(W.b.values())
        if wrows:
            for i in range(N):
                if i in killed:continue
                lhs=[[-r[j] for r in wrows] for j in range(N)]
                sol=linprog([0]*len(wrows),A_ub=lhs,b_ub=[-int(j==i) for j in range(N)],
                            bounds=(None,None),method="highs")
                if not sol.success:continue
                y=[Fraction(float(x)).limit_denominator(10**6) for x in sol.x]
                assert all(sum(a*r[j] for a,r in zip(y,wrows))>=int(i==j) for j in range(N))
                killed.add(i); B.put(add(F[i],G[i]))
        if len(B.b)==old:break

    # Normalizing lowest exponent to zero is a multiplicative homomorphism.
    # Normalized F_i and G_i for a singleton are both exactly 1.
    Shapes=Rows(B.b.values())
    for i in killed:Shapes.put(F[i]);Shapes.put(G[i])
    W=Rows(tuple(x+y for x,y in zip(r[:N],r[N:])) for r in B.b.values())
    M=Rows(tuple(x-y for x,y in zip(r[:N],r[N:])) for r in B.b.values())
    e=[f[:N] for f in F]
    core=[(i,P.index((-x,-y))) for i,(x,y) in enumerate(P) if (-x,-y) in P and (x,y)<(0,0)]
    extra=[i for i,(x,y) in enumerate(P) if (-x,-y) not in P]
    assert len(extra)==2
    i0,j0=core[0]; a,b=extra
    centered=all(M.has(sub(add(e[i],e[j]),add(e[i0],e[j0]))) for i,j in core)
    pairedwidths=all(W.has(sub(e[i],e[j])) for i,j in core)
    pairedshapes=[Shapes.has(sub(G[i],F[j])) for i,j in core]
    equalextra=W.has(sub(e[a],e[b]))
    revextra=Shapes.has(sub(G[a],F[b]))
    print(label,"ordinary cancellation steps (direction, original pair count)",steps)
    print("forced singleton indices",sorted(killed),"extra indices",extra,
          "common center for core:",centered,"paired core widths:",pairedwidths,
          "reflected core shapes:",pairedshapes,
          "equal extra widths:",equalextra,"reflected extra shapes:",revextra)
    # If the core and the extras are separately centrally symmetric,
    # take u perpendicular to BOTH O2-O1 and p-O1, p any core point.
    # Projected support is symmetric about <O1,u> and contains that value.
    print("two-center obstruction, arbitrary masks:",centered and all(pairedshapes) and revextra,
          "; common-step single bands conditional only on equal extra widths:",
          centered and pairedwidths,flush=True)

for label,P in (("S14",S14),("S16",S16),("S18",S18),("A1",A1)):
    structural(label,P)

# Probe the asymmetric S18 space left by the preceding round, rather
# than perturbing most sites in ways already excluded by twice-blocks.
# q>=2 gives the two exceptional columns genuinely different lengths.
# Centers here are in sixths of a height unit; step is 12 in integer z.
def family(q,n15,n17,t,v,w,h):
    s=w+h
    ns=[2,4*q,q,2,q,2,2,2,2*q,q,2,q,4*q,2,n15,n15,n17,n17]
    cs=[0,0,0,6*(s-t),-8*t+5*s,4*t+2*s,-10*t+7*s,
        10*t-s,-8*t+8*s,8*t+s,6*t,6*s,6*s,6*s,6*(s-v),6*v,6*w,6*h]
    return [(x,y,c+6*(2*j-n+1)) for (x,y),c,n in zip(S18,cs,ns) for j in range(n)]
def m(P,u):
    a,b,c=u
    return len({a*x+b*y+c*z for x,y,z in P})
small=sorted({(a,b,c) for a,b,c in product(range(-6,7),range(-6,7),range(1,4))
              if gcd(a,b,c)==1},key=lambda u:(sum(map(abs,u)),u))
# Prefer normals adapted to the height rescaling first.
probes=list(dict.fromkeys([(6*a,6*b,c) for a,b,c in small[:75]]+small))
tally=Counter(); last=None; unresolved=[]
for par in product(range(2,9),range(1,5),range(1,5),*([range(-1,2)]*4)):
    P=family(*par)
    for j,u in enumerate(probes):
        k=m(P,u)
        if k%2:
            tally[j]+=1
            if last is None or j>last[0]:last=(j,par,u,k,len(P))
            break
    else:unresolved.append(par)
print("S18 unequal exceptional widths: tested",sum(tally.values())+len(unresolved),
      "survived finite probes",len(unresolved),"first survivors",unresolved[:5],
      "latest rejection (probe index, parameters, normal, m, size)",last,
      "number of distinct first-witness normals",len(tally))
```
