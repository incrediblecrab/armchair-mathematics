```python
import itertools as it
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

# Simultaneously project certified subsets of all seven defect classes onto
# the SAME unbounded boundary space. A seed with unit slack at the chosen
# facet leaves a zero-slack remainder. Every hive of the remainder has all
# seven slacks zero, so translating different seeds never conflates classes.
# Within a class take the maximum certified multiplicity, not the sum.
n=8
@lru_cache(None)
def lr2(A,B,C):
    if any(a>c for a,c in zip(A,C)) or sum(A)+sum(B)!=sum(C):return 0
    cells=[(r,k) for r in range(len(C)) for k in reversed(range(A[r],C[r]))]
    used=[0]*len(B); T={}
    def rec(t):
        if t==len(cells):return 1
        r,k=cells[t]; z=0
        for l in range(1+T.get((r-1,k),-1),1+min(r,T.get((r,k+1),r))):
            if used[l]==B[l] or (l and used[l]==used[l-1]):continue
            used[l]+=1;T[r,k]=l;z+=rec(t+1);used[l]-=1;del T[r,k]
            if z>=2:return 2
        return z
    return rec(0)

horn=[]
for r in range(1,8):
    ss=list(it.combinations(range(8),r))
    P={s:tuple(reversed([u-h for h,u in enumerate(s)])) for s in ss}
    by=defaultdict(list)
    for s in ss:by[sum(P[s])].append(s)
    for t,I in enumerate(ss):
        for J in ss[t:]:
            for K in by[sum(P[I])+sum(P[J])]:
                if lr2(P[I],P[J],P[K])==1:
                    horn.append((I,J,K))
                    if I!=J:horn.append((J,I,K))
assert len(horn)==8499
mat=np.zeros((len(horn),24),np.int16)
ranks=np.array([len(I) for I,J,K in horn])
for t,(I,J,K) in enumerate(horn):
    mat[t,list(I)]=1;mat[t,[8+j for j in J]]=1;mat[t,[16+k for k in K]]=-1
wey=(ranks==1)|(ranks==7)
req=np.where(wey,1,2)
reps=[(a,b,7-a-b) for a in range(8) for b in range(a,8) if b<=7-a-b]
def gaps(x):return tuple(a-b for a,b in zip(x,x[1:]))
def mask(x):return sum(1<<i for i,d in enumerate(gaps(x)) if d)
def key(x,m,y):return mask(x)|(mask(m)<<7)|(mask(y)<<14)
def cost(s):
    k=v=0
    for i in range(7):
        k=0 if s>>i&1 else k+1; v+=k
    return v
def col(a):return tuple(int(i<a) for i in range(8))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def parts():
    return sorted({add(col(a),col(b)) for a in range(8) for b in range(a+1)
                   if a==0 or a!=b})
# Only seeds whose required gaps are at most 1 enter the universal
# support test. Width <=2 on each normalized input is NECESSARY for
# all seed Weyl slacks <=1 (compare upper/lower Weyl at row i).
parts2=parts()
subs=[list(it.combinations(range(8),h)) for h in range(8)]
def words(m):
    a=sum(t>=1 for t in m);b=sum(t>=2 for t in m)
    for C in subs[a]:
        for D in subs[b]:
            if any(c>d for c,d in zip(C,D)):continue
            N=[[0]*8 for _ in range(8)]
            for c in (C,D):
                for l,r in enumerate(c):N[r][l]+=1
            u=tuple(map(sum,N))
            need=tuple(max(sum(N[r+1][:l+1])-sum(N[r][:l]) for l in range(8))
                       for r in range(7))
            yield u,need,N
def loc(x,N,i,j):
    k=i+j
    d=[x[i+s-1]+sum(N[i+s-1][:s-1])-x[i+s]-sum(N[i+s][:s])
       for s in range(1,j+1)]
    d += [sum(N[a][l] for a in range(k))-sum(N[a][l+1] for a in range(k+1))
          for l in range(j,k)]
    d += [N[a][j] for a in range(k+1,8)]
    assert len(d)==7 and min(d)>=0 and sum(d)==1
    return d.index(1)
seeds=[]; seedhist=Counter()
for m in parts2:
    ww=list(words(m))
    for x in parts2:
        gx=gaps(x)
        by=defaultdict(list)
        for u,ds,N in ww:
            if all(a<=b for a,b in zip(ds,gx)):by[u].append(N)
        for u,NN in by.items():
            y=add(x,u)
            if max(gaps(y))>1 or y[0]-y[7]>2:continue
            vec=np.array(x+m+y,np.int16)
            if np.any(mat[wey]@vec>1):continue
            slack=mat@vec
            assert np.min(slack)>=0
            if np.any(slack>req):continue
            seeds.append((x,m,y,NN))
            seedhist[len(NN)]+=1
print("unconditionally subtractable seed fibers by multiplicity",sorted(seedhist.items()),flush=True)
cs=np.array([cost(i) for i in range(128)])
idx=np.arange(1<<21,dtype=np.int32)
l=idx&127;m=(idx>>7)&127;v=idx>>14
admiss=(cs[l]+cs[m]+cs[v]<=13)&(np.maximum(np.maximum(cs[l],cs[m]),cs[v])<=9)
# Previously closed all-three-(2,2,2,2) support is removed. Other old
# exclusions may depend on gap VALUES and are not subtracted as if the
# entire support had been resolved.
admiss &= idx!=(42|(42<<7)|(42<<14))
def propagate(z):
    for k in range(21):
        h=1<<k
        a=z.reshape(-1,2*h)
        np.maximum(a[:,h:],a[:,:h],out=a[:,h:])
def totals(i,j):
    Z=np.zeros((7,1<<21),np.uint8)
    base=np.zeros(1<<21,np.uint8)
    for x,m,y,NN in seeds:
        d=x[i]+m[j]-y[i+j]
        t=key(x,m,y)
        base[t]=max(base[t],min(4,len(NN)))
        if d!=1:continue
        for a,b in Counter(loc(x,N,i,j) for N in NN).items():
            Z[a,t]=max(Z[a,t],min(4,b))
    propagate(base)
    for z in Z:propagate(z)
    return np.maximum(Z.sum(axis=0,dtype=np.uint8),base)
# Tensor-invariant boundary orientation is (lambda,mu,-reverse(nu));
# permuting the three spectra permutes (i,j,7-i-j). Because all Weyl
# slacks have the same threshold, so do their images. Nonconstant
# deficits/some deficit >=4 need not be imposed for these lower bounds.
rev=np.array([int(f"{s:07b}"[::-1],2) for s in range(128)],np.int32)
oriented=[l,m,rev[v]]
print("orbit: #cost-admissible support triples / #covered by >=4",
      "before and after common-boundary symmetry; final lower-bound histogram",flush=True)
for rep in reps:
    allbounds=np.zeros(1<<21,np.uint8); direct=None
    for pair in set(it.permutations(rep)):
        i,j,h=pair
        bd=totals(i,j)
        for p in it.permutations(range(3)):
            if tuple(rep[t] for t in p)!=pair:continue
            kk=oriented[p[0]]|(oriented[p[1]]<<7)|(rev[oriented[p[2]]]<<14)
            np.maximum(allbounds,bd[kk],out=allbounds)
            if p==(0,1,2):direct=int(np.count_nonzero(admiss&(bd>=4)))
    hist=np.bincount(np.minimum(allbounds[admiss],4),minlength=5)
    print(rep,int(admiss.sum()),direct,int(hist[4]),hist.tolist(),flush=True)
```
