```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import math
import numpy as np

# Unbounded coverage on rank-seven slices: fix ONE normalized input lambda,
# leave the other input and output unbounded. Write nu=mu+w. In the
# straight-tableau LR rule, w is the content and the reading word must be
# ballot starting from mu. Its i-th initial gap need never exceed w[i+1].
# Thus q[i]=min(mu[i]-mu[i+1],w[i+1]) gives a seed with the SAME coefficient.
# The difference from the seed is (0,delta,delta), with its unique integer hive.

n = 7
def part(g):
    return tuple(sum(g[i:]) for i in range(len(g)+1))
def gaps(p):
    return tuple(x-y for x,y in zip(p,p[1:]))
def fc(g):
    t = c = 0
    for v in g:
        t = 0 if v else t+1
        c += t
    return c

def skew_lr(a,b,v,cap=None,words=False):
    if sum(a)+sum(b)!=sum(v) or any(x>y for x,y in zip(a,v)):
        return [] if words else 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={c:k for k,c in enumerate(cells)}
    nb=[(idx.get((i-1,j),-1),idx.get((i,j+1),-1),i) for i,j in cells]
    u,w,out=[0]*len(b),[0]*len(cells),[]
    count=0
    def rec(k):
        nonlocal count
        if k==len(w):
            count+=1
            if words: out.append(tuple(x+1 for x in w))
            return
        t,r,i=nb[k]
        for x in range(w[t]+1 if t>=0 else 0,
                       1+min(i,len(b)-1,w[r] if r>=0 else len(b)-1)):
            if u[x]==b[x] or (x and u[x]==u[x-1]): continue
            u[x]+=1
            w[k]=x
            rec(k+1)
            u[x]-=1
            if cap is not None and count>=cap: return
    rec(0)
    return out if words else count

Irows,Jrows,Krows,Drows=[],[],[],[]
for r in range(1,n):
    S=list(combinations(range(n),r))
    sh={I:tuple(x-j for j,x in reversed(list(enumerate(I)))) for I in S}
    by={}
    for K in S: by.setdefault(sum(sh[K]),[]).append(K)
    for I,J in product(S,repeat=2):
        for K in by.get(sum(sh[I])+sum(sh[J]),[]):
            if skew_lr(sh[I],sh[J],sh[K],2)!=1: continue
            D=tuple(sum(j<t for j in J)-sum(k<t for k in K) for t in range(1,n))
            assert min(D)>=0
            Irows.append([int(i in I) for i in range(n)])
            Jrows.append(J)
            Krows.append([int(i in K) for i in range(n)])
            Drows.append(D)
I,K,D=map(lambda a:np.array(a,dtype=np.int32),(Irows,Krows,Drows))
assert len(I)==2042
# For fixed lambda,w, equal slopes can be combined by taking the smallest
# constant. Only slopes with nonpositive constant can obstruct strictness.
DU,group=np.unique(D,axis=0,return_inverse=True)

def thresholds(lam,w):
    # Distribution of minimal initial ballot gaps of all SSYT(lam,w).
    shape=tuple(x+1 for x in w[1:])
    A=np.zeros(shape,dtype=np.int32)
    cells=[(i,j) for i in range(n) for j in range(lam[i]-1,-1,-1)]
    ix={c:k for k,c in enumerate(cells)}
    nb=[(ix.get((i-1,j),-1),ix.get((i,j+1),-1),i) for i,j in cells]
    used,word,need=[0]*n,[0]*len(cells),[0]*(n-1)
    def visit(k):
        if k==len(cells):
            A[tuple(need)]+=1
            return
        t,r,i=nb[k]
        for x in range(max(i,word[t]+1 if t>=0 else 0),
                       1+(word[r] if r>=0 else n-1)):
            if used[x]==w[x]: continue
            used[x]+=1
            word[k]=x
            if x:
                old=need[x-1]
                need[x-1]=max(old,used[x]-used[x-1])
            visit(k+1)
            if x: need[x-1]=old
            used[x]-=1
    visit(0)
    for axis in range(6): A=np.cumsum(A,axis=axis)
    return A

def facecost_matrix(Q):
    run=np.zeros(len(Q),dtype=np.int32)
    c=run.copy()
    for col in Q.T:
        run=(run+1)*(col==0)
        c+=run
    return c

stats=Counter()
mins={}
att={}
shape_counts=Counter()
first_low=None
for width in (2,3):
    for g in product(range(width+1),repeat=6):
        if sum(g)!=width or fc(g)>5: continue
        lam=part(g)
        iw=I @ np.array(lam,dtype=np.int32)
        # Horns with J=K imply that w is STRICTLY inside the permutahedron
        # of lambda; in particular 1<=w_i<=width-1. No size cutoff on mu.
        for w in product(range(1,width),repeat=n):
            if sum(w)!=sum(lam): continue
            ws=sorted(w,reverse=True)
            if any(sum(ws[:r])>=sum(lam[:r]) for r in range(1,n)): continue
            shape_counts[width,"(lambda,w)"]+=1
            tail=np.array(w[1:],dtype=np.int32)
            A=thresholds(lam,w)
            Q=np.indices(A.shape,dtype=np.int32).reshape(6,-1).T
            B=7*width+1
            U=np.where(Q==tail,B,Q)
            V=U+np.array(gaps(w),dtype=np.int32)
            dim=15-fc(g)-facecost_matrix(U)-facecost_matrix(V)
            idx=np.flatnonzero((dim>=10)&(V.min(axis=1)>=0))
            if not len(idx): continue
            C=np.full(len(DU),10**6,dtype=np.int32)
            np.minimum.at(C,group,iw-K@np.array(w,dtype=np.int32))
            test=C<=0
            if np.any(test):
                idx=idx[np.all(U[idx]@DU[test].T+C[test]>0,axis=1)]
            for d in np.unique(dim[idx]):
                jj=idx[dim[idx]==d]
                vals=A.ravel()[jj]
                key=(width,int(d))
                stats[key]+=len(jj)
                m=int(vals.min())
                if m<mins.get(key,10**9):
                    mins[key]=m
                    j=int(jj[np.argmin(vals)])
                    q=tuple(map(int,Q[j]))
                    mu=part(q)
                    nu=tuple(x+y for x,y in zip(mu,w))
                    assert all(x>=y for x,y in zip(nu,nu[1:]))
                    assert skew_lr(mu,lam,nu)==m
                    att[key]=(lam,mu,nu,w,q)
                if m<4 and first_low is None:
                    j=int(jj[np.argmin(vals)])
                    M=part(tuple(map(int,U[j])))
                    N=tuple(x+y for x,y in zip(M,w))
                    first_low=(lam,M,N,m,int(d))
print("Primitive Horn inequalities:",len(D),"distinct nonnegative slopes:",len(DU))
print("Strict-compatible shape/weight pairs before free-gap tests:",dict(shape_counts))
for key in sorted(stats):
    print("width,dimension",key,"capped classes with Horn-strict lifts",stats[key],
          "exact minimum",mins[key],"one minimizing seed",att[key][:3])
if att:
    key=min(att,key=lambda k:(mins[k],k))
    lam,mu,nu,w,q=att[key]
    print("Four explicit LR words at this seed (shape nu/mu, content lambda):",
          skew_lr(mu,lam,nu,4,True))
print("coefficient below four:",first_low)
```
