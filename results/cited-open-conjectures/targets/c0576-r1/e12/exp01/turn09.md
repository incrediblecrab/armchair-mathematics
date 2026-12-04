```python
from itertools import combinations as C, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

# Sharpen the exclusion: if H is tallest, is bigness even needed?
# Count integral wrong-sign cases BEFORE testing volume, for all h.
E=list(C(range(4),2)); lines=list(C(range(8),2))
F=[[f for f in E if f[0]^f[1]==e[0]^e[1]] for e in E]
stars=[[i for i,e in enumerate(E) if p in e] for p in range(4)]
pairs=[[0,5],[1,4],[2,3]]
planes=[tuple(range(4)),tuple(range(4,8))]+[e+tuple(q+4 for q in f) for i,e in enumerate(E) for f in F[i]]
il=[lines.index(e) for e in E]; ext=sorted(set(range(28))-set(il))
ol=[lines.index((p+4,q+4)) for p,q in E]
tl={(p,q):lines.index((p,q+4)) for p,q in product(range(4),repeat=2)}
above=np.array([[j for j,H in enumerate(planes) if set(e)<=set(H)] for e in lines])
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
                    yield np.ravel(s),g,mark,cap,(tuple(l),len(mark))

def bc(h,x,s,g,mark):
    h=np.broadcast_to(h,(len(x),))
    c=np.column_stack([h,np.full(len(x),g),np.repeat(x,2,axis=1)+s])
    b=np.zeros((len(x),28),int); b[:,il]=x; b[:,mark]=2
    return b,c
def pack(h,b,c):
    a=np.broadcast_to(h,(len(b),))[:,None]+2
    return np.column_stack([np.repeat(c,4,axis=1)-b[:,st].sum(2),
           np.repeat(c,3,axis=1)-b[:,ds].sum(2),a-c[:,hh[:,0]]-c[:,hh[:,1]],
           a-c[:,he[:,0]]-b[:,he[:,1]],a-2-c])
def relax(h,x,s,g,mark,cap):
    b,c=bc(h,x,s,g,mark); u=b.copy(); u[:,ext]=cap[ext]
    return np.column_stack([h+2+2*u-c[:,above].sum(2),pack(h,b,c)])
A=np.vstack([-np.eye(6,dtype=int),np.eye(6,dtype=int),[[int(i in G) for i in range(6)] for G in stars+pairs]])
slope=np.array([0]*6+[1]*13)
test=np.vstack([np.zeros(6,int),np.eye(6,dtype=int)])
tpl=(np.zeros(12,int),0,[],np.zeros(28,int))
u=relax(0,test,*tpl)
lookup={tuple(z):j for j,z in enumerate(A)}
groups=defaultdict(list)
for i,(v,q) in enumerate(zip((u[:1]-u[1:]).T,(relax(1,test[:1],*tpl)-u[:1])[0])):
    j=lookup[tuple(v)] if v.any() else -1
    assert (j<0 and q in (0,1)) or (j>=0 and q==slope[j])
    groups[j,int(q)].append(i)
bs=[]
for s,g,mark,cap,key in branches():
    z=relax(0,test[:1],s,g,mark,cap)[0]
    off=np.zeros(19,int); h0=0
    for (j,q),ids in groups.items():
        w=int(z[ids].min())
        if j>=0: off[j]=min(off[j],w)
        elif q==1: h0=max(h0,-w)
        elif w<0: break
    else: bs.append((s,g,mark,cap,key,off,h0))
def finite_grid(h):
    pair=np.array([(i,j) for i in range(h+1) for j in range(h+1-i)],np.int16)
    i,j=np.repeat(pair,len(pair),axis=0).T
    k,l=np.tile(pair,(len(pair),1)).T
    u=np.maximum(i+k,l+j); w=np.maximum(i+l,k+j)
    S=i+j+k+l; D=i*(i-1)+j*(j-1)+k*(k-1)+l*(l-1)
    mn=np.minimum(i+j,k+l); rows=[]
    for t,v in pair:
        base=(h*(h-1)-t*(t-1)-v*(v-1)-D)//2
        ok=(u<=h-t)&(w<=h-v)&(base+S+t+v-4*h+np.minimum(0,1-h+np.minimum(mn,t+v))<0)
        if ok.any(): rows.append(np.column_stack([np.full(ok.sum(),t),i[ok],k[ok],l[ok],j[ok],np.full(ok.sum(),v)]))
    return np.vstack(rows) if rows else np.empty((0,6),int)
def score(h,x,key):
    l,m=key
    return h*(h-1)//2-(x*(x-1)//2).sum(1)+x@l+m*(1-h)
def exact_min_b(h,b,c):
    a=np.broadcast_to(h,(len(b),))[:,None]+2
    b[:,ext]=np.maximum(b[:,ext],(c[:,above].sum(2)[:,ext]-a+1)//2)
    return b
def volume(h,b,c):
    a=np.broadcast_to(h,(len(b),))+2
    return a**3-(c**3).sum(1)+(2*b**3-3*(a[:,None]+2*b-c[:,above].sum(2))*b*b).sum(1)
def finite(h):
    X=finite_grid(h); cache={}; cnt=Counter(); ex=None
    for s,g,mark,cap,key,off,h0 in bs:
        if h<h0: continue
        if key not in cache:
            p=score(h,X,key); x=X[p<0]
            cache[key]=x,x@A.T
        x,y=cache[key]
        j=np.flatnonzero(off)
        ok=np.all(y[:,j]<=h*slope[j]+off[j],axis=1)
        if not ok.any(): continue
        x=x[ok]; cnt["projected"]+=len(x)
        b,c=bc(h,x,s,g,mark); exact_min_b(h,b,c)
        ok=(pack(h,b,c)>=0).all(1)&(b[:,ext]<=cap[ext]).all(1)
        cnt["packed"]+=int(ok.sum())
        if ok.any():
            V=volume(h,b[ok],c[ok]); cnt["big"]+=int((V>0).sum())
            if ex is None:
                j=np.flatnonzero(ok)[0]
                ex=(s.tolist(),g,mark,x[j].tolist(),int(score(h,x[j:j+1],key)[0]),int(V[0]))
    return dict(cnt),ex
print("h=0..25, tall H required (first example if any):",flush=True)
for h in range(26): print(h,*finite(h),flush=True)

rays=[]
for i in range(6):
    v=np.eye(6,dtype=int)[i]; rows=[]
    gs=[[j for j in G if j!=i] for G in stars+pairs if i in G]
    for s in range(8):
        choices=[[u for u in product(range(s+1),repeat=len(G)) if sum(u)<=s] for G in gs]
        for zs in product(*choices):
            x=[0]*6; x[i]=26-s
            for G,z in zip(gs,zs):
                for j,u in zip(G,z): x[j]=u
            rows.append(x)
    rays.append((26,1,v,np.array(rows)))
for missing in pairs:
    (i,j),(k,l)=[u for u in pairs if u!=missing]
    v=np.ones(6,int); v[missing]=0
    for h in (26,27):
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
@lru_cache(None)
def ray_candidates(key):
    l,m=key; r=[]
    for h,q,v,x in rays:
        Bq=(1+2*m)*q-v@(1+2*np.array(l))
        p=score(h,x,key); dp=score(h+q,x+v,key)-p
        ok=(h*q-x@v<Bq)&((p<0)|(dp<0))
        n=ok.sum()
        if n: r.append(np.column_stack([np.full(n,h),np.full(n,q),x[ok],np.tile(v,(n,1)),p[ok],dp[ok]]))
    return np.vstack(r) if r else np.empty((0,16),int)
def intervals(z,w):
    lo=np.maximum(0,np.where(w>0,-(z//np.maximum(w,1)),0).max(1))
    # Here every finite upper endpoint is <= max(abs(z)), so this
    # positive sentinel cannot exclude an otherwise feasible integer.
    upper=np.where(w<0,z//np.maximum(-w,1),2+abs(z).max(1)[:,None])
    hi=upper.min(1); inf=(w>=0).all(1)
    ok=((w!=0)|(z>=0)).all(1)&(inf|(lo<=hi))
    return lo,hi,inf,ok
cnt=Counter(); ex=[]
for s,g,mark,cap,key,off,h0 in bs:
    r=ray_candidates(key)
    if not len(r): continue
    h,q,x,v,p,dp=r[:,0],r[:,1],r[:,2:8],r[:,8:14],r[:,14],r[:,15]
    z=np.column_stack([h[:,None]*slope+off-x@A.T,-1-p,h-h0])
    w=np.column_stack([q[:,None]*slope-v@A.T,-dp,q])
    lo,hi,inf,ok=intervals(z,w)
    if not ok.any(): continue
    cnt["projected"]+=int(ok.sum())
    h,q,x,v,p,dp,z,w=(t[ok] for t in (h,q,x,v,p,dp,z,w))
    b,c=bc(h,x,s,g,mark); b1,c1=bc(h+q,x+v,s,g,mark)
    t0=c[:,above].sum(2)[:,ext]-(h+2)[:,None]
    dt=(c1-c)[:,above].sum(2)[:,ext]-q[:,None]
    assert (dt<=0).all() and ((dt==0)|(t0<=0)).all()
    exact_min_b(h,b,c); exact_min_b(h+q,b1,c1)
    S=pack(h,b,c)
    z=np.column_stack([z,S,cap[ext]-b[:,ext]])
    w=np.column_stack([w,pack(h+q,b1,c1)-S,b[:,ext]-b1[:,ext]])
    lo,hi,inf,ok=intervals(z,w)
    cnt["packed"]+=int(ok.sum())
    if not ok.any(): continue
    V=volume(h,b,c); dV=volume(h+q,b1,c1)-V
    assert np.array_equal(volume(h+2*q,2*b1-b,2*c1-c),V+2*dV)
    assert np.array_equal(volume(h+3*q,3*b1-2*b,3*c1-2*c),V+3*dV)
    j=np.flatnonzero(ok)[0]
    if len(ex)<3: ex.append((s.tolist(),g,mark,int(h[j]),x[j].tolist(),int(lo[j]),int(p[j]+lo[j]*dp[j]),int(V[j]+lo[j]*dV[j])))
    cnt["big"]+=int(intervals(np.column_stack([z,V-1]),np.column_stack([w,dV]))[3].sum())
print("h>=26 tall H, integral branch/rays:",dict(cnt),"examples",ex)
```
