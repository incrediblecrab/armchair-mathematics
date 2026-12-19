```python
import numpy as np
from itertools import combinations
from collections import Counter

pts = list(range(1,16))
lines = sorted({tuple(sorted((p,q,p^q))) for p,q in combinations(pts,2)})
planes = [tuple(p for p in pts if (p&t).bit_count()%2==0) for t in pts]
L, P = np.array(lines)-1, np.array(planes)-1
I = np.array([[int(p in l) for l in lines] for p in pts])
J = np.array([[int(set(l)<=set(h)) for l in lines] for h in planes])
pencils = np.array([[[i for i,l in enumerate(lines) if p in l and set(l)<=set(h)]
                      for p in h] for h in planes])
rng = np.random.default_rng(126781)
def c2(x): return x*(x-1)//2
def c3(x): return x*(x-1)*(x-2)//6
def sparse(length, cap, height):
    x = np.zeros(length, dtype=np.int64)
    ix = rng.choice(length, int(rng.integers(1+cap)), replace=False)
    x[ix] = rng.integers(1,height+1,len(ix))
    return x

# Precompute the necessary two-plane test, separating pairs that exist
# only for larger n. Distinct planes meeting in rank <=1 need b+b'<=a;
# in rank 2 they need b+b'<=a+c_intersection.
atoms = [(p,) for p in pts]
ctypes = [(set(f),j) for j,fs in enumerate((lines,atoms,[()])) for f in fs]
htypes = [(set(f),j) for j,fs in enumerate((planes,lines,atoms,[()])) for f in fs]
cidx = {(tuple(sorted(f)),j):i for i,(f,j) in enumerate(ctypes)}
pairgroups = [[] for _ in range(7)]
for i,(fi,ji) in enumerate(htypes):
    for k in range(i,len(htypes)):
        fk,jk = htypes[k]
        for common in range(min(ji,jk)+1):
            if i==k and common==ji: continue
            inter = tuple(sorted(fi&fk)),common
            pairgroups[max(3,ji+jk-common)].append((i,k,cidx.get(inter,len(ctypes))))
pairs = {n:np.array(group).T for n,group in enumerate(pairgroups) if group}

A = np.arange(1,41,dtype=np.int64)[None,:]
N = np.arange(3,43,dtype=np.int64)[:,None]
N2,N3 = c2(N),c3(N)
counts = Counter()
by_n,by_mode = Counter(),Counter()
best = []
def pack(x): return [(int(i),int(x[i])) for i in np.flatnonzero(x)]

for trial in range(20000):
    mode = trial%5
    scale = int(rng.integers(2,10))
    c = sparse(35,(0,3,8,4,3)[mode],scale)
    d = sparse(15,(0,0,1,3,2)[mode],max(1,scale//2))
    z = int(mode==4 and rng.integers(5)==0)
    # Use nonuniform positive slack on independently chosen planes of
    # every type, not just thresholded slack on one selected point set.
    b = c[pencils].sum(2).max(1) + sparse(15,(10,6,3,3,3)[mode],scale)
    f = np.maximum(c+d[L].max(1),d[L].sum(1)) + sparse(35,(5,3,2,2,2)[mode],scale)
    e = np.maximum(2*d,d+z) + sparse(15,(2,1,1,1,1)[mode],scale)
    g = 2*z + (int(rng.integers(1,scale+1)) if rng.integers(9)==0 else 0)
    if not (np.any(d) or z or np.any(f>c) or np.any(e) or g): continue
    # For every generated template n>42 is impossible at a<=40:
    # d,z bound n at incident points; otherwise f>c, e>0, or g>0
    # bounds n at a rank-two flat even after its line correction.
    B0,B1,B2 = (b@J)[None,:]+N*f,(I@f)[None,:]+(N-1)*e,e.sum()+(N-2)*g
    k0,k1,k2 = N+3,N+6,N+13
    sc = (c*c).sum()+N*(d*d).sum()+N2*z*z
    st = c2(c).sum()+N*c2(d).sum()+N2*c2(z)
    V = A**3-3*A*sc-((b**3).sum()+N*(f**3).sum()+N2*(e**3).sum()+N3*g**3)
    Q = c3(A-1)-A*st-(c3(b).sum()+N*c3(f).sum()+N2*c3(e).sum()+N3*c3(g))
    for mult,k,B,x in ((1,k0,B0,c),(N,k1,B1,d),(N2,k2,B2,np.array([z]))):
        V += mult*(3*(B@(x*x))[:,None]-2*(k-1)*(x**3).sum())
        Q += mult*(((B+1)@c2(x))[:,None]-(k-1)*((x**3-x)//3).sum())
    sign = (V>0)&(Q<0)
    counts["templates"] += 1
    counts["sign pairs"] += int(sign.sum())
    if not sign.any(): continue
    lower = np.maximum.reduce([
        (B0-(k0-1)*c).max(1), (B1-(k1-1)*d).max(1), (B2-(k2-1)*z)[:,0],
        ((I@c)[None,:]+N*d).max(1), (d.sum()+(N-1)*z)[:,0]])
    ok = sign & (A>=lower[:,None])
    counts["local pairs"] += int(ok.sum())
    if not ok.any(): continue
    bh,ch = np.r_[b,f,e,g],np.r_[c,d,z,0]
    for nmin,(i,k,l) in pairs.items():
        lower[N[:,0]>=nmin] = np.maximum(lower[N[:,0]>=nmin],(bh[i]+bh[k]-ch[l]).max())
    ok &= A>=lower[:,None]
    counts["pair-test survivors"] += int(ok.sum())
    if not ok.any(): continue
    counts["surviving templates"] += 1
    by_mode[mode] += int(ok.sum())
    ni,ai = np.where(ok)
    for n in N[ni,0]: by_n[int(n)] += 1
    # Keep one representative per surviving template; favor margin
    # above the pair-test bound, then small n, then negative Q.
    ix = max(range(len(ni)),key=lambda t:(int(A[0,ai[t]]-lower[ni[t]]),-ni[t],-Q[ni[t],ai[t]]))
    i,j = ni[ix],ai[ix]
    key = (int(A[0,j]-lower[i]),-int(N[i,0]),-int(Q[i,j]),-trial)
    rec = (trial,int(N[i,0]),int(A[0,j]),int(V[i,j]),int(Q[i,j]),
           pack(c),pack(d),z,pack(b),pack(f),pack(e),g)
    best.append((key,rec))
    if len(best)>12: best.sort(reverse=True); best.pop()
print("counts:",dict(counts))
print("pair-test survivors by generator mode:",dict(by_mode),"by n:",dict(sorted(by_n.items())))
print("leading records (trial,n,a,V,Q,c,d,z,b,f,e,g); zero-based sparse indices")
for _,rec in sorted(best,reverse=True)[:6]: print(rec)
```
