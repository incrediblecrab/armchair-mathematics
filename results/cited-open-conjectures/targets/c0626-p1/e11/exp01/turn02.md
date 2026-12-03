```python
from itertools import combinations_with_replacement, product
from collections import Counter
from math import comb
import numpy as np

# Test the 8-direction stratum of the 14 unmarked residual singletons.
# No restriction on where the seven additional pairs lie. If W itself
# splits into equal-sum eight-sets, taking one term of every pair finishes.
# Also, for 7 W-directions, all seven are saturated. An opposite pair
# contributes a free +/-2 to signed length, a same-sign pair a free +/-2
# to signed tag. The marks can contribute to either. Since there are 8
# pairs in all, make both free-variable counts even and cancel by signs.
# This deals with extra pair-only directions not counted on turn 1.
#
# For eight directions keep two independent relations, lifting rank <6
# to rank 6 if necessary. A successful W split upstairs maps downstairs.
# This relaxation is only for the W test; it need not preserve total T.
# Up to GL(2,3), column signs and permutations the 2x8 relation generator
# has columns of five types, with the four projective frequencies sorted.
C=((0,0),(1,0),(0,1),(1,1),(1,2))
UV=tuple(product(range(3),repeat=2))
D=np.array([[(u*a+v*b)%3 for a,b in C] for u,v in UV],dtype=np.int16)
DT=np.array([[(u*a+v*b)%3 for a,b in UV] for u,v in UV],dtype=np.int16)
def sl(n,c):
    if (2*n-c)%4: return 0
    j=(2*n-c)//4
    return comb(n,j) if 0<=j<=n else 0
def st(n,t):
    return sum(comb(n,j) for j in range(n+1) if (2*j-n+t)%3==0)
L=np.array([[sl(n,c) for c in range(-16,17)] for n in range(9)])
F=np.array([[st(n,t) for t in range(3)] for n in range(9)])
# Local mode counts: opposite pair, same + pair, same - pair,
# singleton +, singleton -. Midpoint tags modulo shears are DT[:,j].
def modes(n,free):
    for ns in range(min(n,2)+1):
        for a in range(n-ns+1):
            for b in range(n-ns-a+1):
                for e in range(ns+1):
                    m=(a,b,n-ns-a-b,e,ns-e)
                    if free and (m[2] or m[4]): continue
                    yield m
def cases(ns):
    ms=[tuple(modes(n,i==0)) for i,n in enumerate(ns)]
    def walk(i,k,p):
        if i==5:
            if k==2: yield p
            return
        for m in ms[i]:
            j=k+m[3]+m[4]
            if j<=2 and j+sum(ns[i+1:])>=2:
                yield from walk(i+1,j,p+(m,))
    yield from walk(0,0,())

def analyze(ns,rows):
    A,plus,minus,E,H=np.array(rows,dtype=np.int16).transpose(2,0,1)
    score=np.zeros((len(rows),9),dtype=np.int32)
    ok=np.ones_like(score,dtype=bool)
    for k,d in enumerate(D):
        nz=(d!=0)
        if sum(n for n,used in zip(ns,nz) if used)==3:
            # A weight-three relation can give a forbidden cap triple.
            mism=(minus+H)[:,d==1].sum(1)+(plus+E)[:,d==2].sum(1)
            flexible=(plus+minus)[:,nz].sum(1)
            z=(DT[k]==0)[None,:]
            hit=(flexible[:,None]>=2)|((flexible[:,None]==1)&~z)|((flexible[:,None]==0)&z)
            ok&=~((mism==0)[:,None]&hit)
        valid=(E+H)[:,~nz].sum(1)==0
        if not valid.any(): continue
        cen=np.where(d==2,-1,d)
        c=(E-H-2*(plus-minus))@cen
        x=A[:,~nz].sum(1)
        y=(plus+minus)[:,~nz].sum(1)
        t=DT[k][None,:]
        s=L[x+1,c+16][:,None]*F[y[:,None],t]+L[x,c+16][:,None]*F[y[:,None]+1,t]
        score+=np.where(valid[:,None],s,0).astype(np.int32)
    return score,ok

stats=Counter()
dist=Counter()
best=None
zero_example=None
forms=[]
for n0 in range(9):
    for freq in combinations_with_replacement(range(9),4):
        if sum(freq)!=8-n0 or sum(freq)-max(freq)<3: continue
        ns=(n0,)+freq[::-1]
        rows=list(cases(ns))
        score,ok=analyze(ns,rows)
        stats['codes']+=1
        stats['tag_profiles']+=score.size
        stats['cap_profiles']+=int(ok.sum())
        stats['W_split']+=int(((score>0)&ok).sum())
        bad=ok&(score==0)
        if bad.any():
            stats['codes_with_miss']+=1
            r,t=map(int,np.argwhere(bad)[0])
            if zero_example is None: zero_example=(ns,rows[r],UV[t])
        if ok.any():
            vals,cnt=np.unique(score[ok],return_counts=True)
            dist.update(dict(zip(map(int,vals),map(int,cnt))))
        forms.append((ns,int(ok.sum()),int(bad.sum())))
print("rank-six W projection; profiles (residual symmetries not divided out):",dict(stats))
print("N8(W;target=-sum W) distribution: zero",dist[0],"min positive",
      min((v for v in dist if v),default=None),"max",max(dist,default=None))
print("first cap profile missing W-only split (not a counterexample):",zero_example)
print("counts by number of relation-zero columns (coloops):",
      [(j,sum(c for n,c,b in forms if n[0]==j),sum(b for n,c,b in forms if n[0]==j)) for j in sorted({n[0] for n,c,b in forms})])
```
