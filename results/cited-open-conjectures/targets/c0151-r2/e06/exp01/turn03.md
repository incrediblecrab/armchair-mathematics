```python
from itertools import combinations
from math import lcm
from fractions import Fraction as F
import random
import numpy as np

# KG(9,2): vertices are edges of K9, adjacency means disjointness.
# A clique is a matching, so omega=4. Each color is a star or triangle.
# After s star colors, six colors could cover at most 3(6-s) edges
# of the remaining K_(9-s), which is insufficient for every s.
# Six stars and the remaining triangle achieve chi=7.
assert all((9-s)*(8-s)//2 > 3*(6-s) for s in range(7))
edges=list(combinations(range(9),2))
pos={e:i for i,e in enumerate(edges)}
A=np.array([[int(set(e).isdisjoint(f)) for f in edges] for e in edges],dtype=object)
B=1-A
C=4*B-1
# The nine cycle edges induce complement(C9). In any proper subset
# of them, a matching has size >= ceil(subset size/2), since a proper
# subgraph of C9 is a linear forest (subset size here counts edges).
# Thus neither budget split (1,3) nor (2,2) exists in any positive blowup.
rng=random.Random(82267433)
def eid(a,b): return pos[tuple(sorted((a,b)))]

def exact(w):
    w=np.array(w,dtype=object)
    n=sum(w); d=B@w; mass=n*n-w@d
    if 32*mass<=21*n*n: return None
    L=lcm(*d); h=w*(L//d)
    Q=(C.T*h)@C
    den=16*L
    cross=w@(A*Q)@w
    sq=w@(Q*Q)@w
    def results(c,s,D):
        t=max(F(0),F(-c*D,s)) if s else F(0)
        fixed=(F(9*n*n,16)-mass-F(2*c,D)-F(s,D*D))/(n*n)
        scaled=(F(9*n*n,16)-mass+(F(c*c,s) if c<0 else 0))/(n*n)
        return fixed,scaled,t
    fixed,scaled,t=results(cross,sq,den)
    best=(scaled,F(0),t)
    if scaled<0:
        k=n-4*d
        U=C.T@(h*k)
        V=sum(h*k*k)
        for z in [F(1),F(1,2),F(1,4),F(3,4),F(1,8),F(3,8),F(5,8),F(7,8)]:
            p,q=z.as_integer_ratio()
            a=n*q
            R=a*a*Q+a*p*(U[:,None]+U[None,:])+p*p*V
            _,s,tt=results(w@(A*R)@w,w@(R*R)@w,den*a*a)
            best=max(best,(s,z,tt))
    return F(mass,n*n),fixed,scaled,t,best

cases={}
def add(group,w): cases.setdefault(tuple(w),group)
for k in (3,5,7,9):
    # k cycle edges on the first k points, isolated matching edges on
    # the remaining points. All 36 bags stay positive.
    cyc=[eid(i,(i+1)%k) for i in range(k)]
    pairs=[eid(i,i+1) for i in range(k,9,2)]
    for p in (12,30,100,300):
        for a in range(2,13):
            for b in (1,2,4,8):
                w=[b]*36
                for j in cyc: w[j]=p
                for j in pairs: w[j]=max(1,p*a//2)
                add('symmetric',w)
    for rep in range(1350):
        p=rng.choice([20,60,150,500])
        w=[rng.randint(1,rng.choice([1,1,2,5])) for _ in edges]
        for j in pairs: w[j]=max(1,p*rng.randint(10,100)//25)
        for j in cyc: w[j]=max(1,p*rng.randint(1,65)//25)
        if rep%3==0:
            for j in rng.sample(range(36),rng.randint(1,4)):
                w[j]+=rng.randint(1,p)
        add('perturbed cycle+matching',w)
for rep in range(3200):
    w=[rng.choice([1,1,1,2,3,5]) for _ in edges]
    p=rng.choice([40,100,250,650])
    for i in range(0,8,2): w[eid(i,i+1)]=p*rng.randint(5,60)//20
    for j in rng.sample(range(36),rng.randrange(1,12)):
        w[j]+=max(1,p*rng.randint(1,75)//60)
    add('perturbed matching',w)

stats={}; worst={}; misses=[]
for w,grp in cases.items():
    out=exact(w)
    st=stats.setdefault(grp,[0,0,0,0,0,0])
    st[0]+=1
    if out is None: continue
    delta,f,s,t,best=out
    st[1]+=1; st[2]+=f<0; st[3]+=s<0; st[4]+=best[0]<0
    st[5]+=f<0 and delta>F(45,64)
    for kind,x in [('fixed',f),('scaled',s),('adaptive',best[0])]:
        key=grp,kind
        if key not in worst or x<worst[key][0]:
            worst[key]=(x,w,out)
    if best[0]<0: misses.append((best[0],w,out))
for grp,st in stats.items():
    print(grp,"tested, Ando-eligible, fixed fail, scale fail, adaptive grid fail, fixed fail above 45/64:",st)
    if st[1]:
        for kind in ('fixed','scaled','adaptive'):
            x,w,out=worst[grp,kind]
            print(kind,"worst normalized slack floor ppb",x*10**9//1,"delta",out[0])
for kind in ('fixed','scaled','adaptive'):
    x,w,out=min((v for (g,k),v in worst.items() if k==kind),key=lambda v:v[0])
    print("GLOBAL",kind,"weights",w,"exact (delta,fixed,scaled,t,best):",out)
print("persistent grid failures",len(misses))
```
