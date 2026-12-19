```python
from fractions import Fraction as F
from itertools import product, combinations
from math import lcm
import random
import numpy as np

def matrices(A):
    A=np.array(A,dtype=object)
    return A,1-A,4*(1-A)-1

def measure(M,w,theta=F(0)):
    A,B,C=M
    w=np.array(w,dtype=object)
    n=sum(w); d=B@w
    mass=n*n-w@d
    u,v=theta.as_integer_ratio()
    # Row centering: 4nv*(B-c) = nv*(4B-1) + u*(n-4d).
    P=n*v*C + (u*(n-4*d))[:,None] if u else C
    scale=4*n*v if u else 4
    L=lcm(*d)
    Q=(P.T*(w*(L//d)))@P
    den=L*scale**2
    cross=w@(A*Q)@w
    sq=w@(Q*Q)@w
    goal=F(9*n*n,16)
    fixed=(goal-mass-F(2*cross,den)-F(sq,den**2))/(n*n)
    t=max(F(0),F(-cross*den,sq)) if sq else F(0)
    opt=(goal-mass+(F(cross**2,sq) if cross<0 else 0))/(n*n)
    return F(mass,n*n),fixed,opt,t

# Complement of C9: maximum clique 4 and chi=5. Neither budget split
# exists: any proper induced subgraph of C9 is a forest and hence has
# an independent set of at least half its vertices (rounded up).
A=[[int((i-j)%9 not in (0,1,8)) for j in range(9)] for i in range(9)]
M=matrices(A)
def cyclic_label_score(w):
    # h-5f for labels given by consecutive blocks of lengths 3,2,2,2.
    n=sum(w); m=sum(w[i]*w[j] for i,j in combinations(range(9),2) if A[i][j])
    best=None
    for i in range(9):
        x=(w+w)[i:i+9]
        sizes=[sum(x[:3]),sum(x[3:5]),sum(x[5:7]),sum(x[7:9])]
        cross=(n*n-sum(s*s for s in sizes))//2
        score=cross-m-4*x[0]*x[2]
        best=score if best is None else max(best,score)
    return best

rng=random.Random(92157)
cases={}
def add(group,w): cases.setdefault(tuple(w),group)
for p,q,a,b,k in product([24,28,30,31,32,34,36,38],[10,14,18,22,26],
                         [1,2,4,8,12],[1,3,7,12],[1,10,100]):
    # Core colors (8,0), (2), (4), (6,7); missing rectangle (7,8).
    # Make the three other types singleton without ever deleting them.
    add("missing rectangle",[(p-a)*k,1,q*k,1,q*k,1,(p-b)*k,b*k,a*k])
for _ in range(18000):
    w=[rng.choice([1,2,3,5,8,13,21,34,55,89,144]) for _ in range(9)]
    add("log-grid",w)
for _ in range(7000):
    w=[rng.randrange(1,51) for _ in range(9)]
    add("uniform",w)
stats={}
worst={}
for w,grp in cases.items():
    n=sum(w)
    mass=n*n-sum(x*x+2*x*w[(i+1)%9] for i,x in enumerate(w))
    if 64*mass<=45*n*n: continue
    score=cyclic_label_score(w)
    delta,fixed,opt,t=measure(M,w)
    assert delta==F(mass,n*n)
    for screen in ("Ando",)+(('Ando+9 labels',) if score<0 else ()):
        key=(grp,screen)
        st=stats.setdefault(key,[0,0,0,0])
        st[0]+=1; st[1]+=fixed<0; st[2]+=opt<0
        best=(opt,F(0),t)
        if opt<0:
            best=max((measure(M,w,z)[2],z,measure(M,w,z)[3])
                     for z in [F(i,8) for i in range(9)])
            st[3]+=best[0]<0
        for kind,s in [('fixed',fixed),('scale',opt),('adaptive',best[0])]:
            kk=(key,kind)
            if kk not in worst or s<worst[kk][0]:
                worst[kk]=(s,w,delta,score,t,best)
for key,st in sorted(stats.items()):
    print(key,"eligible/fixed fail/scale fail/1/8-grid fail:",st)
    for kind in ('fixed','scale','adaptive'):
        s,w,delta,score,t,best=worst[key,kind]
        print(kind,"min slack ppb",s*10**9//1,"at",w,
              "density",delta,"cyclic h-5f",score)
        if s<0 or (key[1].endswith('labels') and kind=='fixed'):
            print("  exact slack",s,"fixed-center best t",t,"adaptive (slack,theta,t)",best)
mask=int("2f5babdeeeedddbebffeffe7ff1a76057ffbb7fddbf776fc",16)
T=np.zeros((20,20),dtype=int)
for k,(i,j) in enumerate(combinations(range(20),2)):
    T[i,j]=T[j,i]=(mask>>k)&1
w=(4,8,4,2,4,64,4,64,32,8,32,8,8,64,1,64,1,64,64,64)
for z in [F(0),F(1,2),F(1)]:
    print("previous worst (theta,density,fixed,scaled,t):",z,*measure(matrices(T),w,z))
```
