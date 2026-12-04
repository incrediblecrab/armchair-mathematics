```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from math import comb
from fractions import Fraction
import sympy as sp

seed = ((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
S = sp.symbols("a0 a1 a2 x0 x1 x2")
a, x = S[:3], S[3:]
def edge(i,j):
    return tuple(sorted((i%9,j%9)))
def cross(e,f):
    i,j=e; k,l=f
    return i<k<j<l or k<i<l<j
@lru_cache(None)
def p(e):
    i,j=e
    if j-i in (1,8): return sp.Integer(1)
    if e in seed: return S[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    return sp.cancel((p(edge(i,k))*p(edge(j,l))+p(edge(i,l))*p(edge(j,k)))/p((k,l)))
def numerator(e):
    n,d=sp.fraction(p(e))
    dp=sp.Poly(d,*S).terms()
    assert len(dp)==1 and dp[0][1]==1
    return dict((u,int(c)) for u,c in sp.Poly(n,*S).terms()),dp[0][0]

walk={}
for i in range(3):
    j,k=(i+1)%3,(i+2)%3
    for left in (0,1):
        for right in (0,1):
            e=edge(3*i+2-left,3*j+2-right)
            model=(a[i]*(1+a[i])**left*(1+a[j])**right
                   +x[j]*a[k]*(1+a[i])**left+x[i]*x[j]*a[j])
            n,d=numerator(e)
            assert sp.Poly(model,*S).as_dict()==n,(e,p(e),model)
            walk[e]=(i,left,right)
for i in range(3):
    assert sp.cancel(p(edge(3*i+1,3*i+3))-(1+a[i])/x[i])==0
print("Ptolemy verified: all 12 inter-wing factors, left mark on lengths 0,1 and right mark on length 0; all 3 wing binomials.")

diags=[e for e in combinations(range(9),2) if e[1]-e[0] not in (1,8)]
clusters=[c for c in combinations(diags,6) if all(not cross(e,f) for e,f in combinations(c,2))]
turns=[c for c in clusters if {walk[e][0] for e in c if e in walk}=={0,1,2}]
wing={edge(3*i+1,3*i+3) for i in range(3)}
print("clusters, all-turn clusters, other factors therein:",len(clusters),len(turns),
      sorted({e for c in turns for e in c if e not in walk}))
assert all(e in walk or e in wing or e in seed for c in turns for e in c)
sub={tuple(sorted(t)) for c in turns for n in range(3,7) for t in combinations([e for e in c if e not in seed],n)
     if {walk[e][0] for e in t if e in walk}=={0,1,2}}
print("distinct all-turn noninitial supports by size:",sorted(Counter(map(len,sub)).items()))

family=((2,5),(5,8),(2,8),(2,4),(5,7),(1,8))
assert all(not cross(e,f) for e,f in combinations(family,2))
B=64
units=[B**i for i in range(6)]
def pack(u): return sum(t*h for t,h in zip(u,units))
def unpack(k): return tuple(k//h%B for h in units)
def direct(powers):
    assert 2*sum(powers)+2<B
    prod={0:1}; den=[0]*6
    for e,m in zip(family,powers):
        n,d=numerator(e)
        terms=[(pack(u),c) for u,c in n.items()]
        den=[v+m*w for v,w in zip(den,d)]
        for _ in range(m):
            q=defaultdict(int)
            for u,c in prod.items():
                for v,b in terms: q[u+v]+=c*b
            prod=q
    return prod,den

def ferrers(powers,g):
    # Rotate group g to 0; the free central exponent then belongs to group 1.
    idx=[(g+i)%3 for i in range(3)]
    elig=[powers[3+i] for i in idx]
    r=[powers[i]+t for i,t in zip(idx,elig)]
    ans={}
    for k1 in range(elig[1]+1):
        for k2 in range(elig[2]+1):
            fixed=(0,k1,k2)
            rr=[v-f for v,f in zip(r,fixed)]
            mult=comb(elig[1],k1)*comb(elig[2],k2)
            # Slots of the same endpoint color are indistinguishable:
            # this computes the repeated-column permanent divided by column factorials.
            dp={(0,0,0,0):1}
            for i,n in enumerate(rr):
                for b in range(n):
                    nd=defaultdict(int)
                    for (c0,c1,s,m),v in dp.items():
                        for j in range(3):
                            success=(i==0 and j==0) or (i==1 and j<=1)
                            key=(c0+(j==0),c1+(j==1),s+success,m)
                            nd[key]+=v
                            if i==0 and b<elig[0] and success:
                                nd[key[:3]+(m+1,)]+=v
                    dp=nd
            for (c0,c1,s,m),v in dp.items():
                E=(c0,c1+k1,sum(rr)-c0-c1+k2)
                h=rr[0]+rr[1]-s  # forced group-1 zeros already removed
                loads=(r[2]+h-E[2],h,E[0]-r[0]+h)
                assert min(loads)>=0
                central=(E[0]+k2,E[1]+m,E[2]+k1)
                u=[0]*6
                for i,t in enumerate(idx): u[t],u[3+t]=central[i],loads[i]
                z=pack(u)
                assert z not in ans
                ans[z]=v*mult
    return ans

for powers in [(1,1,1,2,2,2),(2,1,1,3,2,2),(0,2,1,5,3,2)]:
    P,den=direct(powers)
    stats=[]
    for g in range(3):
        F=ferrers(powers,g)
        assert P==F, (powers,g,next((unpack(u),P.get(u),F.get(u)) for u in P.keys()|F.keys() if P.get(u)!=F.get(u)))
        t=(g+1)%3; step=units[t]
        best=None; count=0
        for u,L in P.items():
            R=P.get(u+2*step,0)
            if R:
                M=P.get(u+step,0)
                c=tuple(v-w for v,w in zip(unpack(u+step),den))
                if M*M<L*R: raise AssertionError(("counterexample",powers,t,c,L,M,R))
                count+=1
                if best is None or M*M*best[1]<best[0]*L*R:
                    best=(M*M,L*R,c,(L,M,R))
        stats.append((t,count,None if best is None else (str(Fraction(*best[:2])),best[2],best[3])))
    print("powers",powers,"exact whole-dictionary matches in 3 rotations;",len(P),"terms; (direction,triples,minimum ratio/center/triple):",stats)
```
