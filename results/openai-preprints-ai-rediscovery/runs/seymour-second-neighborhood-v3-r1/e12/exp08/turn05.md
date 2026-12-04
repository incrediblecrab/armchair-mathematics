```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from math import gcd
import numpy as np
import sympy as sp

def rev(F):
    return tuple(sum(((x >> i) & 1) << j for j,x in enumerate(F)) for i in range(len(F)))

def gap(F):
    n=len(F)
    return tuple(tuple(1 if F[i]>>j&1 else -int(any(F[i]>>k&1 and F[k]>>j&1
                     for k in range(n))) for j in range(n)) for i in range(n))

def strong(F):
    for A in (F,rev(F)):
        S=1
        for _ in A:
            for i,r in enumerate(A):
                if S>>i&1: S |= r
        if S != (1<<len(A))-1: return False
    return True

def dot(a,b): return sum(x*y for x,y in zip(a,b))

def relabels(n):
    return [(p,tuple(sum((s>>p[i]&1)<<i for i in range(n)) for s in range(1<<n)))
            for p in permutations(range(n))]

def permute(F,p,t): return tuple(t[F[i]] for i in p)

# Integer cofactors for every 4-active-constraint subsystem of a 5-vertex cone.
C=np.array(list(combinations(range(10),4)))
P4=[(p,(-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2)))
    for p in permutations(range(4))]
def rays5(F):
    H=np.concatenate((np.eye(5,dtype=np.int64),-np.array(gap(F),dtype=np.int64).T))
    T=H[C]
    K=np.zeros((len(C),5),dtype=np.int64)
    for j in range(5):
        c=[i for i in range(5) if i!=j]
        for p,s in P4:
            K[:,j]+=((-1)**j*s)*T[:,0,c[p[0]]]*T[:,1,c[p[1]]]*T[:,2,c[p[2]]]*T[:,3,c[p[3]]]
    signs=K@H.T
    valid=np.concatenate((K[np.min(signs,axis=1)>=0],-K[np.max(signs,axis=1)<=0]))
    out=set()
    for a in valid:
        v=tuple(map(int,a))
        if any(v): out.add(tuple(x//gcd(*v) for x in v))
    assert out
    return tuple(sorted(out))

reps=[]
cones={}
pairs=list(combinations(range(5),2))
P5=relabels(5)
for code in product(range(3),repeat=10):
    f=[0]*5
    for (i,j),c in zip(pairs,code):
        if c==1: f[i]|=1<<j
        if c==2: f[j]|=1<<i
    F=tuple(f)
    if F in cones: continue
    E=rays5(F)
    reps.append(F)
    for p,t in P5:
        B=permute(F,p,t)
        if B not in cones: cones[B]=tuple(tuple(y[i] for i in p) for y in E)
assert (len(reps),len(cones))==(582,59049)

def compress(mask,d):
    return (mask% (1<<d)) | ((mask>>(d+1))<<d)

@lru_cache(maxsize=60000)
def local(F,I):
    # I: vertices pointing into the omitted root. This alone determines its signed column.
    col=tuple(1 if I>>i&1 else -int(bool(F[i]&I)) for i in range(5))
    v=tuple(dot(a,col) for a in cones[F])
    return max(v)>0,min(v)>0

def deletions(F,B):
    return [(tuple(compress(x,d) for i,x in enumerate(F) if i!=d),compress(B[d],d))
            for d in range(6)]

def options(F,B):
    ds=deletions(F,B)
    ans=[]
    for d,(G,I) in enumerate(ds):
        E=cones[G]
        col=tuple(1 if I>>i&1 else -int(bool(G[i]&I)) for i in range(5))
        o={}
        for p in E:
            h=dot(p,col)
            if h<=0: continue
            for q in E:
                k=1+max(0,-dot(q,col))//h
                a=tuple(k*x+y for x,y in zip(p,q))
                y=a[:d]+(0,)+a[d:]
                mask=sum(1<<j for j in range(6) if y[j])
                if mask in o: continue
                assert dot(a,col)>0 and all(dot(a,c)<=0 for c in zip(*gap(G)))
                assert all(j==d or dot(y,c)<=0 for j,c in enumerate(zip(*gap(F))))
                o[mask]=y
        ans.append(o)
    return ans

P6=relabels(6)
D=[(p,(-1)**sum(p[i]>p[j] for i,j in combinations(range(6),2)))
   for p,_ in P6 if all(p[i]!=i for i in range(6))]
L=(1<<len(D))-1
Pbits=sum(1<<k for k,(p,s) in enumerate(D) if s==1)
bits=[[sum(1<<k for k,(p,s) in enumerate(D) if m>>p[i]&1)
       for m in range(64)] for i in range(6)]

def signs(o):
    order=sorted(range(6),key=lambda i:len(o[i]))
    found={}
    for s,target in ((1,Pbits),(-1,L^Pbits)):
        @lru_cache(None)
        def dfs(t,a):
            if not a&target: return None
            if t==6: return () if not a&(L^target) else None
            i=order[t]
            for m in o[i]:
                rest=dfs(t+1,a&bits[i][m])
                if rest is not None: return ((i,m),)+rest
            return None
        w=dfs(0,L)
        if w is not None:
            rows=tuple(o[i][m] for i,m in sorted(w))
            assert s*sp.Matrix(rows).det()>0
            found[s]=rows
    return found

ct=Counter()
rankdata=Counter()
viable=set()
example={}
for F in reps:
    B=rev(F)
    for I in range(32):
        if not local(F,I)[0]: continue
        for O in range(32):
            if O&I or not local(B,O)[0]: continue
            G=tuple(x+((I>>i&1)<<5) for i,x in enumerate(F))+(O,)
            if not strong(G): continue
            A=rev(G)
            tests=[local(H,S) for H,S in deletions(G,A)+deletions(A,G)]
            if not all(t[0] for t in tests): continue
            key=min(permute(G,p,t) for p,t in P6)
            if key in viable: continue
            viable.add(key)
            clean=all(t[1] for t in tests)
            ct["positive option every deletion both ways"]+=1
            ct["all rays positive both ways"]+=clean
            Y=signs(options(G,A)); Z=signs(options(A,G))
            m=sp.Matrix(gap(G)); det=m.det()
            rankdata[(m.rank(),clean,bool(Y),bool(Z))]+=1
            ct["support sign forced both ways"]+=bool(Y and Z)
            ct["nonsingular M"]+=bool(det)
            opp=[s for s in Y if -s in Z]
            ct["opposite"]+=bool(opp)
            if opp and "opposite" not in example:
                s=opp[0]
                example["opposite"]=(G,clean,det,Y[s],Z[-s])
            mis=[s for s in Y if det*s<0]+[s for s in Z if det*s<0]
            ct["forced mismatch against nonzero det M"]+=bool(mis)
            if mis and "mismatch" not in example:
                example["mismatch"]=(G,clean,det,Y,Z)
print("order 6, isomorphism classes:",dict(ct))
print("by (rank, all clean, forward forced, reverse forced):",dict(rankdata))
print("witnesses:",example)
```
