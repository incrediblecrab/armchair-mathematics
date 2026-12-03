```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd

def A(k):
    return ({(3*i-1,-1) for i in range(-k,k+2)}
            | {(2*i-1,0) for i in range(-3*k-2,3*k+4) if i!=1}
            | {(3*i+1,1) for i in range(-k-1,k+1)} | {(-1,2)})

def twice(B):
    D=defaultdict(list)
    for p,q in combinations(sorted(B),2):
        a,b=q[0]-p[0],q[1]-p[1]
        g=gcd(a,b)
        D[a//g,b//g].append((p,q,g))
    return [v for v in D.values() if len(v)==2]

X,Z=A(1),A(5)
dirs={ax:twice(B) for ax,B in ((0,X),(2,Z))}
act={ax:{p for ch in ds for u,v,g in ch for p in (u,v)} for ax,ds in dirs.items()}
G={(x,y,z) for x,y in X for z,Y in Z if Y==y}

# Keep the entire joint grid except cells whose reflection is unavailable
# on a middle fiber appearing in a product. All active fibers are now fixed.
full={(x,y,z) for x,y,z in G if not (y==0 and
      (((x,y) in act[0] and (-z,y) not in Z) or
       ((z,y) in act[2] and (-x,y) not in X)))}
free={p for p in full if p[1]==0 and (p[0],0) not in act[0] and (p[2],0) not in act[2]}
fixed=full-free
assert {(x,y) for x,y,z in full}==X and {(z,y) for x,y,z in full}==Z
assert X-{(x,y) for x,y,z in fixed}=={(-1,0)}
assert Z-{(z,y) for x,y,z in fixed}=={(-1,0)}
for ax,ds in dirs.items():
    f=defaultdict(list)
    for p in fixed: f[p[ax],p[1]].append(p[2-ax])
    nend=ncoef=0
    for (p,q,g),(r,s,t) in ds:
        assert len({p,q,r,s})==4
        P,Q=[Counter(scale*(b-a) for a in f[i] for b in f[j])
             for i,j,scale in ((p,q,t),(r,s,g))]
        assert (min(P),max(P))==(min(Q),max(Q))
        lo,hi=min(P),max(P)
        assert P[lo]==P[hi]==Q[lo]==Q[hi]==1
        nend+=2
        for depth in range((hi-lo)//2+1):
            for e in {lo+depth,hi-depth}:
                assert (P[e]-Q[e])%2==0
                ncoef+=1
    print("axis",ax,"matched extrema",nend,"aligned coefficients",ncoef)

# Enumerate the free-region endpoint tuples in BOTH shadows. Only the
# x=-1 row and z=-1 column have nonfixed endpoints. Their shared bit is
# a single variable, including when one end imposes 1 and the other 0.
for ax,B in ((0,X),(2,Z)):
    for p in B-{(-1,0)}:
        h=[s[2-ax] for s in full if (s[ax],s[1])==p]
        H=[s[2-ax] for s in fixed if (s[ax],s[1])==p]
        assert (min(h),max(h))==(min(H),max(H))

def endpoints(ax):
    row=sorted((p[2-ax],p) for p in free if p[ax]==-1)
    for i,(lo,_) in enumerate(row):
        for j in range(i,len(row)):
            ones={row[i][1],row[j][1]}
            zeros={p for k,(h,p) in enumerate(row) if not i<=k<=j}
            yield ones,zeros
hist=Counter()
for l0,h0 in endpoints(0):
    for l2,h2 in endpoints(2):
        on,off=l0|l2,h0|h2
        if not on&off:
            hist[len(free)-len(on)-len(off)]+=1
total=sum(v*(1<<d) for d,v in hist.items())
r=sum(p[0]==-1 for p in free)
c=sum(p[2]==-1 for p in free)
f=len(free)
assert total==(1<<f)-(1<<(f-r))-(1<<(f-c))+(1<<(f-r-c+1))
print("fixed/free cells",len(fixed),f,"variable row/column lengths",r,c)
print("compatible joint endpoint tuples",sum(hist.values()),"free bits range",min(hist),max(hist))
print("full masks with both shadows",total,"even generic count",total//2)

# A single direct projection certificate for EVERY one of those masks.
L={x-z for x,y,z in fixed}
assert L=={x-z for x,y,z in full}
print("uniform normal (1,0,-1): m =",len(L),"levels",sorted(L))
```
