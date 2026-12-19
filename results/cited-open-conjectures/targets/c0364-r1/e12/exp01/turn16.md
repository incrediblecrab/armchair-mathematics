```python
from collections import Counter
from itertools import combinations, product
from functools import lru_cache
import numpy as np

# Combine the positive six-row formula with the Horn-strict factors
# from Turn 15. Allow simultaneous unit ties on ANY subset of rows.
# A faster preliminary screen: compare all complementary Weyl slacks
# on the entire unbounded gap cell, not just at its smallest point.
def parts(g):
    return tuple(sum(g[i:]) for i in range(len(g)+1))
def cost(p):
    return sum(m*(m-1)//2 for m in Counter(p).values())
def drop(p,i):
    return p[:i]+p[i+1:]
def bound(d):
    return min(4,max(1,d+1))

pats=[(g,parts(g),cost(parts(g))) for g in product((0,1),repeat=7)
      if cost(parts(g))<=9]
us=[a for a in pats if a[0][0] and a[0][1]]
vs=[a for a in pats if not a[0][0] and a[0][1]]
# nu2>nu3 is forced by the rank-two screen since mu2>mu3.
uv=[(a,b) for a,b in product(us,vs) if a[2]+b[2]<=13]
Y=np.array([a[0]+b[0] for a,b in uv],dtype=np.int16)
uc=np.array([a[2] for a,b in uv])
vc=np.array([b[2] for a,b in uv])
u7=[a[1][:1]+a[1][2:] for a,b in uv]
v7=[b[1][1:] for a,b in uv]
cost7=np.array([cost(a)+cost(b) for a,b in zip(u7,v7)])
# E=(i,j,k) is a zero-based complementary equality in the child.
# Parent nu1=nu2; use nu2 in place of nu1 for an omitted top index.
Es=[(i,j,i+j-6) for i in range(1,7) for j in range(7) if i+j>=6]
def parent(E):
    i,j,k=E
    return i+1, j+int(j!=0), k+1 if k else (0 if j==0 else 1)
Weyl=[(i,j,i+j-7) for i,j in product(range(8),repeat=2) if i+j>=7]
assert all(parent(E) in Weyl for E in Es)
def gaprow(t):
    i,j,k=t
    return tuple(-int(h>=i) for h in range(7))+tuple(-int(h>=j) for h in range(7))+tuple(int(h>=k) for h in range(7))
weyl=np.array(list(map(gaprow,Weyl)),dtype=np.int16)
diffs=[weyl-np.array(gaprow(parent(E)),dtype=np.int16) for E in Es]
# On each u,v support, positive gaps are variables >=1, except mu1-mu2
# which equals delta2-2. At d>=5 we treat this as an unbounded gap >=3.
posUV=[((D[:,8:]>0).astype(np.int16)@Y[:,1:].T)>0 for D in diffs]
offUV=[D[:,8:]@Y[:,1:].T for D in diffs]
cost6=np.array([[cost(drop(a,j))+cost(drop(b,k)) for a,b in zip(u7,v7)]
                for i,j,k in Es])

def low(k,y):
    return sum(bool(y[p] and sum(y[:p]) and
                    all(t-int(i==p)<=k[i] for i,t in enumerate(y)) and
                    y[p]<=k[p]+y[p-1])
               for p in range(1,6))
def credits(k,y):
    return tuple(int(bool(y[i] and k[i] and
                          all(t<=k[j]+int(j==i+1) for j,t in enumerate(y))))
                 for i in range(6))
@lru_cache(None)
def profiles(k0,d):
    ix=tuple(i for i,v in enumerate(k0) if v)
    big=tuple(i for i in ix if k0[i]>=2)
    ans=[]
    for sz in range(3):
        if sz==2 and d>=5: continue
        for S in combinations(big,sz):
            k=tuple(d if i in S else t for i,t in enumerate(k0))
            A=parts(k)[1:]
            ys={}
            def require(y,missing=None):
                y=tuple(y)
                if y[0]>k[0] or any(A[i]+y[i]<A[i+1]+y[i+1] for i in range(5)): return
                if y not in ys or missing is None: ys[y]=missing
                elif ys[y]!=missing: raise AssertionError((S,y))
            if len(S)==2:
                for t in range(d+1):
                    y=[0]*6; y[S[0]]=t; y[S[1]]=d-t
                    require(y)
            for s in S:
                y=[0]*6; y[s]=d; require(y)
                for t in range(6):
                    if t==s: continue
                    v=y.copy(); v[s]-=1; v[t]+=1; require(v)
                    for w in range(t,6):
                        if w==s: continue
                        z=v.copy(); z[s]-=1; z[w]+=1
                        require(z,t if t==w else None)
            rec=[(low(k,y),credits(k,y),m) for y,m in ys.items()]
            if sum(n for n,cr,m in rec if m is None)<4:
                ans.append((S,rec))
    return ans

totals=Counter(); residue=Counter(); ex={}
for lg,_,lc in pats:
    if lg[0]: continue
    ids=np.flatnonzero(lc+uc+vc<=13)
    if not len(ids): continue
    for ks in product(*[(1,2) if t else (0,) for t in lg[1:]]):
        ix=[i for i,v in enumerate(ks) if v]
        gg=(0,)+ks
        l=parts(gg)
        # A gap labelled 2 means >=2. If a cost term treats it as 2,
        # increasing it cannot make a new plateau in either child.
        c7={}
        for s in ix:
            a=list(l[1:]); a[s+1]+=1; c7[s]=cost(a)
        for d in (3,4,5):
            n=len(ids)
            cb=np.zeros((6,n),dtype=np.int16)
            tied=np.zeros((6,n),dtype=bool)
            for s in ix:
                cb[s]=np.clip(16-c7[s]-cost7[ids],1,4)
            for z,E in enumerate(Es):
                i,j,k=E; s=i-1
                if s not in ix: continue
                D=diffs[z]
                sign=(D[:,:7]>0)@np.array([v==2 for v in gg])
                if d==5: sign=sign|(D[:,7]>0)
                c=D[:,:7]@np.array(gg,dtype=np.int16)+(d-2)*D[:,7]
                dominated=np.any(~(sign[:,None]|posUV[z][:,ids]) &
                                 (c[:,None]+offUV[z][:,ids]<0),axis=0)
                ok=~dominated
                tied[s]|=ok
                f=np.clip(11-cost(drop(l[1:],i))-cost6[z,ids],1,4)
                cb[s]=np.where(ok,np.minimum(cb[s],f),cb[s])
            best=np.full(n,4,dtype=np.int16)
            for S,rec in profiles(ks,d):
                base=np.zeros(n,dtype=np.int16)
                cr=np.zeros_like(cb)
                for m,credit,miss in rec:
                    ok=1 if miss is None else ~tied[miss]
                    base+=m*ok
                    cr+=np.array(credit,dtype=np.int16)[:,None]*ok
                unmet=np.maximum(0,cb-cr)
                for s in S: unmet[s]=0
                lb=base+np.maximum(unmet.max(axis=0),(unmet.sum(axis=0)+1)//2)
                best=np.minimum(best,lb)
            totals[d]+=n
            for t in range(1,4):
                sel=np.flatnonzero(best==t)
                for a in sel:
                    j=ids[a]
                    slots=tuple(i for i in ix if tied[i,a])
                    key=(d,t,len(ix),len(slots))
                    residue[key]+=1
                    ex.setdefault(key,(ks,uv[j][0][0],uv[j][1][0],slots,tuple(map(int,cb[:,a]))))
print("Flat leading pairs, mu2>mu3, any number of complementary unit ties.")
print("Cell counts per d (5 denotes all >=5):",sorted(totals.items()))
print("Residual cells by (d,lower bound,#addable,#possibly affected):",sorted(residue.items()))
print("First surviving support per type:",sorted(ex.items()))
```
