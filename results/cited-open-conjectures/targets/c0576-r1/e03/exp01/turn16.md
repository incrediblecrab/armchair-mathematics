```python
from itertools import combinations, permutations, product
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# For bounded maximum plane height M, try to exclude entire tails in a.
# Average the exact line and plane tables over the automorphism group.
# Drop cross-plane compatibility, but keep the conditional pencil slack
# separately for each line orbit and each value of b. A lower bound >-1
# for P in this relaxation excludes every integral counterexample.
pts=[1<<i for i in range(8)]
pairs=[17,34,68,136]
L=[x for x in range(256) if x.bit_count()==2]
Q=[x|y for x,y in combinations(pairs,2) if x|y!=85]
H=sorted(Q+[x for x in range(256) if x.bit_count()==3 and
            all(x&h!=x for h in Q)])
G=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for fl in range(16):
        g=[0]*256
        for s in range(1,256):
            i=(s&-s).bit_length()-1
            g[s]=g[s&(s-1)]|1<<(pi[i%4]+4*((i//4)^((fl>>(i%4))&1)))
        G.append(g)
typ={s:min(g[s] for g in G) for s in L+H}
lr=sorted(set(typ[l] for l in L));hr=sorted(set(typ[h] for h in H))
mult=Counter(typ.values())
reps=lr+hr
k={l:sum(l&h==l for h in H) for l in lr}
def C(n,j):return comb(n,j) if n>=j else 0
def prepare(M):
    tabs=[]
    for l in lr:
        for b in range(M+1):tabs.append((l,b,None,0,0))
    for h in hr:
        J=[l for l in L if h&l==l]
        stars=[[i for i,l in enumerate(J) if p&l] for p in pts if p&h]
        match=[(i,j) for i,j in combinations(range(len(J)),2) if J[i]&J[j]==0]
        seen=set()
        for b in product(range(M+1),repeat=len(J)):
            c0=max(sum(b[i] for i in st) for st in stars)
            if c0>M or any(b[i]+b[j]>M for i,j in match):continue
            sig=tuple(sorted((typ[l],x) for l,x in zip(J,b)))
            for c in range(max([c0]+[b[i]+b[j] for i,j in match]),M+1):
                if (sig,c) in seen:continue
                seen.add((sig,c))
                pc=-C(c,3)+sum(C(y,3)+(c-y)*C(y,2) for y in b)
                vc=-c**3+sum(3*c*y*y-2*y**3 for y in b)
                tabs.append((h,c,sig,pc,vc))
    return tabs

def certificate(a,M,tab):
    groups={s:i for i,s in enumerate(reps)}
    ib={(l,b):i for i,(l,b) in enumerate(product(lr,range(M+1)))}
    ne=len(reps)+len(ib);nu=len(ib)+3
    entries=[];co=[];gid=[]
    def add(i,j,x):
        if x:entries.append((i,j,x))
    for j,(s,y,pat,p,v) in enumerate(tab):
        gid.append(groups[s])
        add(groups[s],j,1)
        if pat is None:
            b=y;t=ib[s,b]
            add(len(reps)+t,j,-k[s])
            add(ne+t,j,-(a-b))
            p=-((a-b-1)*C(b,2)+C(b,3))
            v=-(3*a*b*b-2*b**3)
            add(ne+nu-3,j,b*b)
            add(ne+nu-2,j,C(b,2))
        else:
            c=y
            for (l,b),n in Counter(pat).items():
                t=ib[l,b]
                add(len(reps)+t,j,n)
                add(ne+t,j,n*(c-b))
        add(ne+nu-1,j,-v)
        co.append(p)
    rr,jj,xx=zip(*entries)
    A=coo_matrix((np.array(xx,np.int64),(rr,jj)),shape=(ne+nu,len(tab))).tocsr()
    # a*deg(D^2 alpha)>=V>=1, since a*alpha-D is effective.
    # deg(D^2 alpha)=a^2-sum b^2. The rank-three stone game then
    # gives sum C2(b)<=C2(a-1), using [empty,E] and each [p,E].
    rhs=np.array([mult[s] for s in reps]+[0]*len(ib)+[0]*len(ib)
                 +[a*a-1,C(a-1,2),a**3-1],dtype=np.int64)
    co=np.array(co,np.int64)
    ans=linprog(co,A_eq=A[:ne],b_eq=rhs[:ne],A_ub=A[ne:],b_ub=rhs[ne:],
                bounds=(0,None),method="highs")
    assert ans.success,ans.message
    # Exact weak-duality certificate. Rounding need not give a feasible
    # dual: subtract its worst reduced-cost deficit for each table group.
    scale=100000
    Y=np.rint(scale*np.r_[ans.eqlin.marginals,ans.ineqlin.marginals]).astype(np.int64)
    Y[ne:]=np.minimum(Y[ne:],0)
    red=scale*co-A.T@Y
    mn=np.full(len(reps),2**60,dtype=np.int64)
    np.minimum.at(mn,gid,red)
    Y[:len(reps)]+=mn
    assert np.min(scale*co-A.T@Y)>=0 and max(Y[ne:])<=0
    low=int(Y@rhs)+scale*C(a-1,3)
    return -((-low)//scale)

start=monotonic()
for M in (2,3,4,5,6):
    tab=prepare(M)
    # Once this elementary bound becomes nonnegative with nonnegative
    # forward difference, every larger a is excluded without solving.
    stop=12
    while (C(stop-1,3)-41*C(M,3)-28*(stop-1)*C(M,2)<0
           or C(stop-1,2)<28*C(M,2)):stop+=1
    unresolved=[];bounds={}
    for a in range(12,stop):
        lb=certificate(a,M,tab)
        bounds[a]=lb
        if lb<0:unresolved.append(a)
    tail=1+max([11]+unresolved)
    print("max c <=",M,"aggregate states",len(tab),"unresolved a>=12",unresolved,
          "all a >=",tail,"excluded; crude tail starts",stop,
          "integer P bounds near threshold",{a:bounds[a] for a in range(max(12,tail-2),min(stop,tail+3))},
          "seconds",round(monotonic()-start,1),flush=True)
```
