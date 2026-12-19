```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import numpy as np

def parts(g):
    return tuple(sum(g[i:]) for i in range(len(g)+1))
def cost(p):
    return sum(m*(m-1)//2 for m in Counter(p).values())
def drop(p,i):
    return p[:i]+p[i+1:]

# Flat leading pairs, q=mu2-mu3>0, d=delta2>=3. By the rank-two
# screen, nu2-nu3=q+e with e>=0. Normalize nu1=lambda1+mu2-1.
# This gives an absolute gap expression for every complementary slack:
# slack(i,j,k)=C(i,j,k).gaps-1. A unit tie means C.gaps=2.
def coeff(i,j,k):
    a=[int(t<i) for t in range(7)]
    b=[int(t<j)-int(t<1) for t in range(7)]
    c=[-int(t<k) for t in range(7)]
    b[1]+=c[1]  # substitution nu2-nu3=q+e
    return tuple(a+b+c)

weyls=[(i,j,i+j-7) for i,j in product(range(8),repeat=2) if i+j>=7]
Es=[(i,j,i+j-6) for i in range(1,7) for j in range(7) if i+j>=6]
def parent(E):
    i,j,k=E
    return i+1,j+int(j!=0),k+1 if k else (0 if j==0 else 1)
assert all(parent(E) in weyls for E in Es)
W=np.array([coeff(*t) for t in weyls],dtype=np.int16)
D=[]
rhs=[]
for E in Es:
    a=np.array(coeff(*parent(E)),dtype=np.int16)
    # Differences must be >=0; the next two rows enforce the tie.
    D.append(np.vstack((W-a,a,-a)))
    rhs.append(np.array([0]*len(W)+[2,-2],dtype=np.int16))

pats=[(g,parts(g),cost(parts(g))) for g in product((0,1),repeat=7)
      if cost(parts(g))<=9]
uv=[(a,b) for a,b in product(pats,repeat=2)
    if a[0][0] and a[0][1] and not b[0][0] and b[0][1] and a[2]+b[2]<=13]
Y=np.array([a[0]+b[0] for a,b in uv],dtype=np.int16)
Y[:,8]=0             # lower endpoint of the independent e coordinate
free=Y.copy()
free[:,8]=1          # e is unrestricted above
cu=np.array([a[2]+b[2] for a,b in uv])
u7=[u[1][:1]+u[1][2:] for u,v in uv]
v7=[v[1][1:] for u,v in uv]
c7=np.array([cost(a)+cost(b) for a,b in zip(u7,v7)])
c6=np.array([[cost(drop(a,j))+cost(drop(b,k)) for a,b in zip(u7,v7)]
             for i,j,k in Es])
off=[a[:,8:]@Y[:,1:].T for a in D]
plus=[((a[:,8:]>0).astype(np.int16)@free[:,1:].T)>0 for a in D]

def marks(k,y):
    return sum(bool(y[p] and sum(y[:p]) and
                    all(t-int(i==p)<=k[i] for i,t in enumerate(y)) and
                    y[p]<=k[p]+y[p-1]) for p in range(1,6))
def credits(k,y):
    return tuple(int(bool(y[i] and k[i] and
                          all(t<=k[j]+int(j==i+1) for j,t in enumerate(y))))
                 for i in range(6))

@lru_cache(None)
def profiles(k0,d):
    big=tuple(i for i,v in enumerate(k0) if v>=2)
    out=[]
    for sz in range(3):
        if sz==2 and d>=5: continue
        for S in combinations(big,sz):
            k=tuple(d if i in S else t for i,t in enumerate(k0))
            A=parts(k)[1:]
            ys={}
            def require(y,missing=None):
                y=tuple(y)
                if y[0]>k[0] or any(A[i]+y[i]<A[i+1]+y[i+1] for i in range(5)):
                    return
                # Several sources can force the same continuation. This
                # is a disjunction, not multiple continuation copies.
                ys.setdefault(y,set()).add(missing)
            if sz==2:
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
            rec=[(marks(k,y),credits(k,y),() if None in opts else tuple(sorted(opts)))
                 for y,opts in ys.items()]
            if sum(m for m,_,opts in rec if not opts)<4: out.append((S,rec))
    return out

def bounds(recs,cb,tie):
    n=cb.shape[1]; best=np.full(n,4,dtype=np.int16)
    for S,rec in recs:
        base=np.zeros(n,dtype=np.int16); cr=np.zeros_like(cb)
        for m,c,opts in rec:
            ok=1 if not opts else np.any(~tie[list(opts)],axis=0)
            base+=m*ok
            cr+=np.array(c,dtype=np.int16)[:,None]*ok
        unmet=np.maximum(0,cb-cr)
        if S: unmet[list(S)]=0
        best=np.minimum(best,base+np.maximum(unmet.max(axis=0),(unmet.sum(axis=0)+1)//2))
    return best

tot=Counter(); before=Counter(); rem=Counter(); examples={}
for lg,_,lc in pats:
    if lg[0]: continue
    ids=np.flatnonzero(lc+cu<=13)
    if not len(ids): continue
    for ks in product(*[(1,2) if t else (0,) for t in lg[1:]]):
        gg=(0,)+ks
        l=parts(gg); ix=tuple(i for i,v in enumerate(ks) if v)
        strict=np.zeros((6,len(ids)),dtype=np.int16)
        for s in ix:
            a=list(l[1:]); a[s+1]+=1
            strict[s]=np.clip(16-cost(a)-c7[ids],1,4)
        fact={z:np.clip(11-cost(drop(l[1:],i))-c6[z,ids],1,4)
              for z,(i,j,k) in enumerate(Es) if i-1 in ix}
        cb0=strict.copy()
        for z,f in fact.items():
            s=Es[z][0]-1; cb0[s]=np.minimum(cb0[s],f)
        for d in (3,4,5):
            rec=profiles(ks,d); tot[d]+=len(ids)
            # Initially permit every possible tie, even on a nonaddable
            # row. Only tighten the screen on cells still below four.
            prelim=bounds(rec,cb0,np.ones_like(cb0,dtype=bool))
            ids0=np.flatnonzero(prelim<4); before[d]+=len(ids0)
            if not len(ids0): continue
            jj=ids[ids0]; cb=strict[:,ids0].copy()
            tie=np.ones_like(cb,dtype=bool)
            for s in ix: tie[s]=False
            viable={}
            for z,f in fact.items():
                a=D[z]; s=Es[z][0]-1
                pos=np.any((a[:,:7]>0)&(np.array(gg)==2),axis=1)
                if d==5: pos|=(a[:,7]>0)
                c=a[:,:7]@np.array(gg,dtype=np.int16)+(d-2)*a[:,7]-rhs[z]
                ok=~np.any(~(pos[:,None]|plus[z][:,jj])&(c[:,None]+off[z][:,jj]<0),axis=0)
                viable[z]=ok; tie[s]|=ok
                cb[s]=np.where(ok,np.minimum(cb[s],f[ids0]),cb[s])
            final=bounds(rec,cb,tie)
            assert np.all(final>=prelim[ids0])
            for t in np.flatnonzero(final<4):
                j=jj[t]
                poss=tuple(Es[z] for z,ok in viable.items() if ok[t])
                key=(d,int(final[t]),len(ix),len(set(e[0] for e in poss)))
                rem[key]+=1
                examples.setdefault(key,(ks,uv[j][0][0],uv[j][1][0],poss,tuple(map(int,cb[:,t]))))
print("d=5 denotes every d>=5. Counts include infeasible support cells.")
print("Total:",sorted(tot.items()),"before tie comparisons:",sorted(before.items()))
print("Residual (d,lower bound,addable rows,possibly tied addable rows):",sorted(rem.items()))
print("Rebuildable first residual per group:",sorted(examples.items()))
```
