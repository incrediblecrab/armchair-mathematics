```python
from itertools import combinations as C, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

# Independent all-height check for the specified case in which H is tallest.
# Minimize over rational inner heights, without imposing V>0, using one
# parametric vertex computation rather than truncating h or sampling rays.
E=list(C(range(4),2)); lines=list(C(range(8),2))
F=[[f for f in E if f[0]^f[1]==e[0]^e[1]] for e in E]
stars=[[i for i,e in enumerate(E) if p in e] for p in range(4)]
pairs=[[0,5],[1,4],[2,3]]
planes=[tuple(range(4)),tuple(range(4,8))]+[e+tuple(q+4 for q in f) for i,e in enumerate(E) for f in F[i]]
il=[lines.index(e) for e in E]; ext=sorted(set(range(28))-set(il))
ol=[lines.index((p+4,q+4)) for p,q in E]
tl={(p,q):lines.index((p,q+4)) for p,q in product(range(4),repeat=2)}
above=np.array([[i for i,H in enumerate(planes) if set(e)<=set(H)] for e in lines])
st=np.array([[lines.index(e) for e in C(H,2) if p in e] for H in planes for p in H])
ds=np.array([[lines.index(u),lines.index(v)] for H in planes for u,v in C(list(C(H,2)),2) if not set(u)&set(v)])
hh=np.array([(i,j) for i,H in enumerate(planes) for j,G in enumerate(planes[:i]) if set(H).isdisjoint(G)])
he=np.array([(i,j) for i,H in enumerate(planes) for j,e in enumerate(lines) if set(H).isdisjoint(e)])
acts=[]
for pi in permutations(range(4)):
    for t in range(4):
        rows=[]
        for i,e in enumerate(E):
            j=E.index(tuple(sorted(pi[u] for u in e)))
            rows.append((j,F[j].index(tuple(sorted(pi[q]^t for q in F[i][0])))))
        acts.append(rows)
def image(s,act):
    z=[None]*6
    for v,(j,f) in zip(s,act): z[j]=v[::-1] if f else v
    return tuple(z)
def branches():
    seen=set()
    for s in product([(0,0),(0,1),(1,0),(1,1),(2,0),(0,2)],repeat=6):
        if s in seen: continue
        seen.update(image(s,act) for act in acts)
        k=[[s[i][int(q not in F[i][0])] for q in range(4)] for i in range(6)]
        T=[(p,q) for p,q in tl if all(k[i][q]==2 for i in stars[p])]
        O=[f for f in E if all(k[i][f[0]]==2 for i in range(6) if f in F[i])]
        for bits in product(range(2),repeat=len(T)):
            tr=[u for u,b in zip(T,bits) if b]
            for o in [None]+O:
                l=np.array([-int(2 in v) for v in s])
                mark=[tl[u] for u in tr]
                for p,q in tr: l[stars[p]]+=1
                if o:
                    mark.append(ol[E.index(o)])
                    l[[i for i in range(6) if o in F[i]]]+=1
                for g in ([2] if o else range(3)):
                    cap=np.ones(28,int); cap[mark]=2
                    for (p,q),j in tl.items(): cap[j]=min(cap[j],*(k[i][q] for i in stars[p]))
                    for f,j in zip(E,ol): cap[j]=min(cap[j],g,*(k[i][f[0]] for i in range(6) if f in F[i]))
                    yield np.ravel(s),g,mark,cap,tuple(l),len(mark)
def slack(h,x,s,g,mark,cap):
    c=np.empty((len(x),14),int)
    c[:,0]=h; c[:,1]=g; c[:,2:]=np.repeat(x,2,axis=1)+s
    b=np.zeros((len(x),28),int); b[:,il]=x; b[:,mark]=2
    u=b.copy(); u[:,ext]=cap[ext]
    return np.column_stack([h+2+2*u-c[:,above].sum(2),
        np.repeat(c,4,axis=1)-b[:,st].sum(2), np.repeat(c,3,axis=1)-b[:,ds].sum(2),
        h+2-c[:,hh[:,0]]-c[:,hh[:,1]], h+2-c[:,he[:,0]]-b[:,he[:,1]],h-c])
A=np.vstack([-np.eye(6,dtype=int),np.eye(6,dtype=int),[[int(i in G) for i in range(6)] for G in stars+pairs]])
slope=np.array([0]*6+[1]*13)
X=np.vstack([np.zeros(6,int),np.eye(6,dtype=int)])
tpl=(np.zeros(12,int),0,[],np.zeros(28,int))
u=slack(0,X,*tpl)
lookup={tuple(z):j for j,z in enumerate(A)}
groups=defaultdict(list)
for i,(v,q) in enumerate(zip((u[:1]-u[1:]).T,(slack(1,X[:1],*tpl)-u[:1])[0])):
    j=lookup[tuple(v)] if v.any() else -1
    assert (j<0 and q in (0,1)) or (j>=0 and q==slope[j])
    groups[j,int(q)].append(i)

# Exact determinants for *all* bases, including singular ones.
ix=np.array(list(C(range(19),6))); M=A[ix]
D={():np.ones(len(ix),int)}
for k in range(1,7):
    for J in C(range(6),k):
        D[J]=sum((-1)**(k-1+i)*M[:,k-1,j]*D[J[:i]+J[i+1:]] for i,j in enumerate(J))
det=abs(D[tuple(range(6))]); nz=det!=0
ix,M,d=ix[nz],M[nz],det[nz]
adj=np.rint(np.linalg.inv(M)*d[:,None,None]).astype(int)
assert np.all(M@adj==np.eye(6,dtype=int)*d[:,None,None])
ys=(adj@slope[ix][...,None])[:,:,0]
W=d[:,None]*slope-ys@A.T
qa=d*d-(ys*ys).sum(1)
print("exact invertible bases and determinant histogram:",len(ix),sorted(Counter(d.tolist()).items()),flush=True)
cases=Counter()
for s,g,mark,cap,l,m in branches():
    z=slack(0,X[:1],s,g,mark,cap)[0]
    off=np.zeros(19,int); h0=0
    for (j,q),ids in groups.items():
        v=int(z[ids].min())
        if j>=0: off[j]=min(off[j],v)
        elif q==1: h0=max(h0,-v)
        elif v<0: break
    else: cases[tuple(off),h0,l,m]+=1

@lru_cache(maxsize=32)
def vertex_intervals(off,h0):
    off=np.array(off)
    yo=(adj@off[ix][...,None])[:,:,0]
    Z=d[:,None]*off-yo@A.T
    lo=np.maximum(h0,np.max(np.where(W>0,-(Z//np.maximum(1,W)),h0),axis=1))
    ub=Z//np.maximum(1,-W)
    # A finite endpoint has absolute value at most max |Z|. Use -1 for infinity.
    inf=~(W<0).any(1)
    hi=np.min(np.where(W<0,ub,1+abs(Z).max()),axis=1)
    ok=((W!=0)|(Z>=0)).all(1)&(inf|(lo<=hi))
    ii=np.nonzero(ok)[0]
    return ii,yo[ii],lo[ii],np.where(inf[ii],-1,hi[ii])

stats=Counter(); ex=[]; neg_by_min=Counter()
for (off,h0,l,m),mult in sorted(cases.items()):
    ii,y,lo,hi=vertex_intervals(off,h0)
    if not len(ii): continue
    a=qa[ii]; d1=d[ii]; v=ys[ii]; l=np.array(l)
    b=-(1+2*m)*d1*d1-2*(v*y).sum(1)+d1*(v@(1+2*l))
    c=2*m*d1*d1-(y*y).sum(1)+d1*(y@(1+2*l))
    # 2 d^2 P = a h^2 + b h + c on this integer interval.
    # Check endpoints, the nearest integers to a convex minimum, and
    # negative tails explicitly; no finite-height cutoff.
    def value(z): return (a*z+b)*z+c
    hh0=np.maximum(lo,(-b)//np.maximum(1,2*a))
    hh1=np.maximum(lo,((-b)//np.maximum(1,2*a))+1)
    def clamp(z): return np.where(hi<0,z,np.minimum(z,hi))
    choices=np.vstack([lo,np.where(hi<0,lo,hi),clamp(hh0),clamp(hh1)])
    vals=np.stack([value(z) for z in choices])
    idx=vals.argmin(0); col=np.arange(len(ii))
    bad=vals[idx,col]<0
    neg_tail=(hi<0)&((a<0)|((a==0)&(b<0)))
    stats["feasible branches"]+=mult
    if (bad|neg_tail).any():
        stats["rationally negative branches"]+=mult
        stats["unboundedly negative branches"]+=mult*int(neg_tail.any() or ((hi<0)&(a==0)&(b==0)&(c<0)).any())
        if bad.any():
            htest=choices[idx,col]
            neg_by_min[int(htest[bad].min())]+=mult
            j=np.flatnonzero(bad)[0]; h=int(htest[j])
            if len(ex)<4: ex.append((h,(h*v[j]+y[j]).tolist(),int(d1[j]),int(value(htest)[j]),2*int(d1[j])**2))
print("distinct projected programs",len(cases),"multiplicity",sum(cases.values()))
print("all-height parametric rational-vertex result:",dict(stats))
print("h of earliest sampled negative vertex minima:",sorted(neg_by_min.items()))
print("examples (h,x numerator,denominator,P numerator,denominator):",ex)
```
