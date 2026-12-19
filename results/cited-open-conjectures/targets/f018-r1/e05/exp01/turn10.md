```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from fractions import Fraction
from random import Random
import sympy as sp

# At a collision rotate its group to 0. Before fixing either adjacent
# mark count, retain U = twos among left-ineligible copies and V = zeros
# among right-eligible copies. Test whether their JOINT polynomial is
# stable: this would handle fixed left marks even for negative base charge.
def edge(i,j): return tuple(sorted((i%9,j%9)))
def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b
seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
wings=[edge(3*i+1,3*i+3) for i in range(3)]
walk={edge(3*i+2-l,3*i+5-r):(i,l,r)
      for i in range(3) for l in (0,1) for r in (0,1)}
D=sorted(set(walk)|set(wings))
def config(s,p):
    groups=[[] for _ in range(3)]; W=[0]*3
    for e,m in zip(s,p):
        if e in wings: W[wings.index(e)]+=m
        else:
            i,l,r=walk[e];groups[i].extend([(l,r)]*m)
    return tuple(tuple(g) for g in groups),W
def collision(s):
    g,_=config(s,(1,)*len(s))
    return all(g) and len({l for l,r in g[0]})==len({r for l,r in g[0]})==2
ss=[s for n in range(3,7) for s in combinations(D,n)
    if not any(cross(e,f) for e,f in combinations(s,2)) and collision(s)]
ss.sort(key=lambda s:(len(s),s))
@lru_cache(None)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def split0(group):
    P={(0,0,0,0):1}
    for l,r in group:
        Q=defaultdict(int)
        for (z,t,u,v),c in P.items():
            Q[z,t,u,v]+=c
            Q[z+1,t,u,v+r]+=c
            Q[z,t+1,u+1-l,v]+=c
        P=Q
    ans=defaultdict(list)
    for (z,t,u,v),c in P.items():ans[z,t].append((u,v,c))
    return ans
@lru_cache(maxsize=40000)
def rest(n,m,B,L,W,t1,z1,t2,z2,k):
    if min(t1,z1,t2,z2)<0 or t1+z1>n or t2+z2>m:return 0
    return C(n-z1,t1)*C(m-t2,z2)*sum(
        C(W,w)*C(B,i)*C(n-i,z1-i)*C(L,k-w-i)*C(m-(k-w-i),t2)
        for w in range(min(W,k)+1) for i in range(min(B,z1,k-w)+1))
def joint(groups,W,h,k):
    N=list(map(len,groups));d=[N[i-1]-h[i] for i in range(3)]
    A=sum(1-l for l,r in groups[0]);B=sum(r for l,r in groups[1])
    L=sum(l for l,r in groups[2])
    assert all(r for l,r in groups[2]) and not any(l for l,r in groups[1])
    base=W[0]+N[0]-A+d[0]
    F=Counter()
    for (z,t),sub in split0(groups[0]).items():
        t1=z-d[1];z2=t+d[0]
        if not 0<=t1<=N[1] or not 0<=z2<=N[2]:continue
        ways=sum(rest(N[1],N[2],B,L,W[2],t1,d[2]+v,v,z2,k)
                 for v in range(max(0,-d[2]),min(N[2]-z2,N[1]-t1-d[2])+1))
        if ways:
            for u,v,c in sub:
                assert base+u>=0
                F[u,v]+=c*ways
    return F,base

def layer(groups,W,rng):
    z=[];t=[];o=W[2]
    for i,g in enumerate(groups):
        # Sample compositions, not just independent uniform walks.
        n=len(g); a=rng.randrange(n+1);b=rng.randrange(n-a+1)
        states=[0]*a+[2]*b+[1]*(n-a-b);rng.shuffle(states)
        z.append(a);t.append(b)
        for (l,r),v in zip(g,states):
            if i==1:o+=r*(v==0)
            if i==2:o+=l*(v!=2)
    return tuple(len(groups[i-1])-z[i-1]+t[i] for i in range(3)),rng.randrange(o+1)

V=sp.symbols('a0 a1 a2 x0 x1 x2')
@lru_cache(None)
def pto(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return V[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    def P(u,v):return pto(edge(u,v))
    return sp.cancel((P(i,k)*P(j,l)+P(i,l)*P(j,k))/P(k,l))
rad=48;unit=[rad**i for i in range(6)]
@lru_cache(None)
def terms(e):
    n,d=sp.fraction(pto(e))
    assert d==sp.prod(v for v,f in zip(V,seed) if cross(e,f))
    return tuple((sum(u*b for u,b in zip(exp,unit)),int(c)) for exp,c in sp.Poly(n,*V).terms())
def direct(s,p):
    assert 2*sum(p)+2<rad
    A={0:1}
    for e,m in zip(s,p):
        for _ in range(m):
            P=defaultdict(int)
            for u,c in A.items():
                for v,b in terms(e):P[u+v]+=b*c
            A=P
    return A

def rayleigh(F,x,y):
    f=fx=fy=fxy=0
    for (i,j),c in F.items():
        f+=c*x**i*y**j
        if i:fx+=c*i*x**(i-1)*y**j
        if j:fy+=c*j*x**i*y**(j-1)
        if i*j:fxy+=c*i*j*x**(i-1)*y**(j-1)
    return fx*fy-f*fxy
def actual(F,b):
    H=Counter()
    for (u,v),n in F.items():
        for i in range(b+u+1):
            t=n*C(b+u,i)
            for j in range(v+1):H[i,j]+=t*C(v,j)
    return H

stats=Counter(); obs={};best=None; rng=Random(100613)
for s in ss:
    for scheme in range(3):
        p=tuple((1+(i%3) if scheme==0 else
                 (4 if e in walk and walk[e][0]==0 else 1) if scheme==1 else
                 1+rng.randrange(5)) for i,e in enumerate(s))
        if sum(p)<9:p=(p[0]+9-sum(p),*p[1:])
        G,W=config(s,p); N=list(map(len,G))
        den=tuple(sum(m for e,m in zip(s,p) if cross(e,f)) for f in seed)
        P=direct(s,p) if scheme==0 else None
        stats['products']+=1
        seen=set()
        for trial in range(85):
            h,k=layer(G,W,rng)
            if (h,k) in seen:continue
            seen.add((h,k));F,b=joint(G,W,h,k);assert F
            E=[N[i]+h[i-1]-h[(i+1)%3] for i in range(3)]
            H=actual(F,b)
            if P is not None:
                root=sum(v*w for v,w in zip((*E[:2],E[2]+k,*h),unit))
                for i in range(W[0]+N[0]+N[2]+1):
                    for j in range(N[0]+1):
                        assert H.get((i,j),0)==P.get(root+i*unit[0]+j*unit[1],0)
                stats['whole bivariate slices matched to Ptolemy']+=1
            stats['joint slices']+=1
            for j,step in enumerate(((1,0),(0,1))):
                a,c=step
                for (i,l),L in H.items():
                    R=H.get((i+2*a,l+2*c),0)
                    if not R:continue
                    M=H.get((i+a,l+c),0);num=M*M;d=L*R
                    stats['actual positive-endpoint triples']+=1
                    if best is None or num*best[1]<best[0]*d:
                        center=tuple(v-w for v,w in zip((E[0]+i+a,E[1]+l+c,E[2]+k,*h),den))
                        best=(num,d,s,p,j,center,(L,M,R))
                    if num<d:
                        print("VIOLATION seed,support,powers,direction,center,triple",seed,*best[2:],flush=True)
                        raise SystemExit
            if len(F)<=2:continue
            for label,grid in [('nonnegative',(0,1,3,7)),('signed',(-3,-1,0,1,2))]:
                fail=next(((x,y,d) for x in grid for y in grid if (d:=rayleigh(F,x,y))<0),None)
                if fail:
                    stats[label+' Rayleigh obstructions']+=1
                    cand=(s,p,h,k,b,sorted(F.items()),fail)
                    if label not in obs or (len(F),sum(p),len(s))<obs[label][0]:
                        obs[label]=((len(F),sum(p),len(s)),cand)

print("Collision supports in orientation 0:",len(ss),"statistics:",dict(stats))
print("Minimum actual ratio",Fraction(*best[:2]),"support,powers,direction,Laurent center,triple",best[2:])
for label,(_,data) in obs.items():
    print(label,"joint-stability obstruction ONLY; support,powers,loads,third mark count,base,F[(u,v)],(x,y,Rayleigh difference):",data)
```
