```python
from itertools import combinations as C, permutations, product
from collections import Counter
import numpy as np

E=list(C(range(4),2))
F=[[f for f in E if f[0]^f[1]==e[0]^e[1]] for e in E]
stars=[[i for i,e in enumerate(E) if p in e] for p in range(4)]
pairs=[[0,5],[1,4],[2,3]]
edges=list(C(range(8),2))
planes=[tuple(range(4)),tuple(range(4,8))]+[e+tuple(q+4 for q in f) for i,e in enumerate(E) for f in F[i]]
inc=np.array([[set(e)<=set(H) for H in planes] for e in edges],int)
il=[edges.index(e) for e in E]
ol=[edges.index((p+4,q+4)) for p,q in E]
tl={(p,q):edges.index((p,q+4)) for p,q in product(range(4),repeat=2)}
st=np.array([[p in e and set(e)<=set(H) for e in edges] for H in planes for p in H],int)
dis=np.array([[e==u or e==v for e in edges] for H in planes for u,v in C(list(C(H,2)),2) if not set(u)&set(v)],int)
hh=np.array([(i,j) for i,H in enumerate(planes) for j,G in enumerate(planes[:i]) if set(H).isdisjoint(G)])
he=np.array([(i,j) for i,H in enumerate(planes) for j,e in enumerate(edges) if set(H).isdisjoint(e)])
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
        T=[(p,q) for p,q in product(range(4),repeat=2) if all(k[i][q]==2 for i in stars[p])]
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
                    yield np.ravel(s),g,mark,(tuple(map(int,l)),len(mark))

# All integral offsets in the isotropic strips, at their least allowed
# h >= 26 for each residue. Each row generates an infinite integer ray.
rays=[]
for i in range(6):
    v=np.eye(6,dtype=int)[i]
    gs=[[j for j in G if j!=i] for G in stars+pairs if i in G]
    rows=[]
    for s in range(8):
        choices=[[u for u in product(range(s+1),repeat=len(g)) if sum(u)<=s] for g in gs]
        for zs in product(*choices):
            x=[0]*6; x[i]=26-s
            for g,z in zip(gs,zs):
                for j,u in zip(g,z): x[j]=u
            rows.append(x)
    rays.append((26,1,v,np.array(rows)))
for missing in pairs:
    (i,j),(k,l)=[u for u in pairs if u!=missing]
    v=np.ones(6,dtype=int); v[missing]=0
    for h in [26,27]:
        rows=[]
        for s in range(10):
            for d in range(s+1):
                f=s-d
                for I in range(h-d-(h+f)//2,(h+f)//2+1):
                    for K in range(h-f-(h+d)//2,(h+d)//2+1):
                        for U,W in product(range(s//2+1),repeat=2):
                            x=[0]*6
                            x[i],x[j],x[k],x[l]=I,h-d-I,K,h-f-K
                            x[missing[0]],x[missing[1]]=U,W
                            if min(x)>=0 and all(sum(x[u] for u in G)<=h for G in stars+pairs): rows.append(x)
        rays.append((h,2,v,np.array(rows)))
cache={}
def candidates(key):
    if key in cache: return cache[key]
    l,m=key
    r=[]
    for h,q,v,x in rays:
        Bq=(1+2*m)*q-v@(1+2*np.array(l))
        strip=h*q-x@v<Bq
        def score(t):
            z=x+t*v; H=h+t*q
            return H*(H-1)//2-(z*(z-1)//2).sum(1)+z@l+m*(1-H)
        p0=score(0); dp=score(1)-p0
        ok=strip&((p0<0)|(dp<0))
        if ok.any():
            r.append(np.column_stack([np.full(ok.sum(),h),np.full(ok.sum(),q),x[ok],np.tile(v,(ok.sum(),1)),p0[ok],dp[ok]]))
    cache[key]=np.vstack(r) if r else np.empty((0,16),dtype=int)
    return cache[key]

# Intersect t>=0 with rows z+t*w>=0; hi=-1 denotes infinity.
def cut(lo,hi,z,w):
    if z.ndim==1: z,w=z[:,None],w[:,None]
    lo=np.maximum(lo,np.max(np.where(w>0,-(z//np.maximum(w,1)),0),axis=1))
    ub=z//np.maximum(-w,1)
    has=(w<0).any(1)
    bound=np.min(np.where(w<0,ub,np.max(abs(z),axis=1)[:,None]+1),axis=1)
    hi=np.where(has,np.where(hi<0,bound,np.minimum(hi,bound)),hi)
    ok=~((w==0)&(z<0)).any(1)&(~has|(bound>=0))&((hi<0)|(hi>=lo))
    return lo,hi,ok

stats=Counter(); ex=[]; worst=0
for s,g,mark,key in branches():
    r=candidates(key)
    if not len(r): continue
    h,q,x,v,p,dp=r[:,0],r[:,1],r[:,2:8],r[:,8:14],r[:,14],r[:,15]
    c=np.column_stack([h,np.full(len(h),g),np.repeat(x,2,axis=1)+s])
    dc=np.column_stack([q,np.zeros(len(h),dtype=int),np.repeat(v,2,axis=1)])
    excess=c@inc.T-(h+2)[:,None]
    dex=dc@inc.T-q[:,None]
    ext=[j for j in range(28) if j not in il]
    # The minimum exterior b enforced by delta>=0 is constant along each ray.
    assert (dex[:,ext]<=0).all() and ((dex[:,ext]==0)|(excess[:,ext]<=0)).all()
    b=np.maximum(0,(excess+1)//2); b[:,il]=x
    cap=np.ones(28,dtype=int); cap[mark]=2
    ok=(b[:,ext]<=cap[ext]).all(1)
    b[:,mark]=2
    db=np.zeros_like(b); db[:,il]=v
    lo,hi,okp=cut(np.zeros(len(h),int),np.full(len(h),-1),-1-p,-dp)
    ok &= okp
    def constrain(z,w):
        global lo,hi,ok
        lo,hi,good=cut(lo,hi,z,w)
        ok &= good
    def volume(t):
        H=h+t*q; B=b+t*db; G=c+t*dc
        delta=(H+2)[:,None]+2*B-G@inc.T
        return (H+2)**3-(G**3).sum(1)+(2*B**3-3*delta*B**2).sum(1)
    V=volume(0); dV=volume(1)-V
    assert np.array_equal(volume(2),V+2*dV) and np.array_equal(volume(3),V+3*dV)
    constrain(V-1,dV)
    stats["big/wrong sign"]+=int(ok.sum())
    if not ok.any(): continue
    constrain(np.repeat(c,4,axis=1)-b@st.T,np.repeat(dc,4,axis=1)-db@st.T)
    constrain(np.repeat(c,3,axis=1)-b@dis.T,np.repeat(dc,3,axis=1)-db@dis.T)
    stats["also local"]+=int(ok.sum())
    if not ok.any(): continue
    constrain((h+2)[:,None]-c[:,hh[:,0]]-c[:,hh[:,1]],q[:,None]-dc[:,hh[:,0]]-dc[:,hh[:,1]])
    constrain((h+2)[:,None]-c[:,he[:,0]]-b[:,he[:,1]],q[:,None]-dc[:,he[:,0]]-db[:,he[:,1]])
    stats["also disjoint pairs"]+=int(ok.sum())
    if not ok.any(): continue
    constrain(h[:,None]-c,q[:,None]-dc)
    stats["also H tallest"]+=int(ok.sum())
    if ok.any() and len(ex)<4:
        j=np.flatnonzero(ok)[0]
        ex.append((s.tolist(),g,mark,r[j].tolist(),int(lo[j]),int(hi[j]),int(V[j]),int(dV[j])))
print("isotropic offset grids:",[len(z) for _,_,_,z in rays])
print("distinct score/rays attaining P<0 at some integer t:",sum(map(len,cache.values())))
print("all h>=26, counts of branch/rays with nonempty exact integer t interval:",dict(stats))
print("first remaining:",ex)
```
