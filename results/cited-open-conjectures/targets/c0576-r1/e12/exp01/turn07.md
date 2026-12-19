```python
from itertools import combinations as C, permutations, product
from collections import Counter
import numpy as np
from time import monotonic

E=list(C(range(4),2)); edges=list(C(range(8),2))
F=[[f for f in E if f[0]^f[1]==e[0]^e[1]] for e in E]
stars=[[i for i,e in enumerate(E) if p in e] for p in range(4)]
pairs=[[0,5],[1,4],[2,3]]
planes=[tuple(range(4)),tuple(range(4,8))]+[e+tuple(q+4 for q in f) for i,e in enumerate(E) for f in F[i]]
il=[edges.index(e) for e in E]
ol=[edges.index((p+4,q+4)) for p,q in E]
tl={(p,q):edges.index((p,q+4)) for p,q in product(range(4),repeat=2)}
ext=sorted(set(range(28))-set(il))
above=np.array([[i for i,H in enumerate(planes) if set(e)<=set(H)] for e in edges])
st=np.array([[edges.index(e) for e in C(H,2) if p in e] for H in planes for p in H])
ds=np.array([[edges.index(u),edges.index(v)] for H in planes for u,v in C(list(C(H,2)),2) if not set(u)&set(v)])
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
                    if any(cap[j]<2 for j in mark): continue
                    yield np.ravel(s),g,mark,cap,(tuple(l),len(mark))

def heights(h,x,s,g,mark):
    c=np.empty((len(x),14),int)
    c[:,0]=h; c[:,1]=g; c[:,2:]=np.repeat(x,2,axis=1)+s
    b=np.zeros((len(x),28),int); b[:,il]=x; b[:,mark]=2
    return b,c
def pack(h,b,c):
    return [np.repeat(c,4,axis=1)-b[:,st].sum(2),
            np.repeat(c,3,axis=1)-b[:,ds].sum(2),
            h+2-c[:,hh[:,0]]-c[:,hh[:,1]],
            h+2-c[:,he[:,0]]-b[:,he[:,1]]]
def relaxed(h,x,s,g,mark,cap):
    b,c=heights(h,x,s,g,mark)
    u=b.copy(); u[:,ext]=cap[ext]
    return np.column_stack([h+2+2*u-c[:,above].sum(2),*pack(h,b,c)])

A=np.vstack([-np.eye(6,dtype=int),np.eye(6,dtype=int),[[int(i in G) for i in range(6)] for G in stars+pairs]])
testx=np.vstack([np.zeros(6,int),np.eye(6,dtype=int)])
zero=testx[:1]
tpl=(np.zeros(12,int),0,[],np.zeros(28,int))
u=relaxed(0,testx,*tpl)
B=(u[:1]-u[1:]).T
hs=(relaxed(1,zero,*tpl)-u[:1])[0]
lookup={tuple(z):j for j,z in enumerate(A)}
groups={}
for i,v in enumerate(B):
    key=(lookup[tuple(v)] if v.any() else -1,int(hs[i]))
    groups.setdefault(key,[]).append(i)
bs=[]
for s,g,mark,cap,key in branches():
    const=relaxed(0,zero,s,g,mark,cap)[0]
    bounds=[(j,d,int(min(const[ix]))) for (j,d),ix in groups.items()]
    bs.append((s,g,mark,cap,key,bounds))

# Universal lower bound: at most one marked transverse line at each
# inner point and at most one marked outer edge. Drop all restrictions
# on whether these marks and the six negative n_e terms can coexist.
def prefilt(h):
    pair=np.array([(i,j) for i in range(h+1) for j in range(h+1-i)],np.int16)
    y1,y2=np.repeat(pair,len(pair),axis=0).T
    y3,y4=np.tile(pair,(len(pair),1)).T
    # (x1,x4)=(y1,y2); (x2,x3)=(y3,y4).
    U=np.maximum(y1+y3,y4+y2); W=np.maximum(y1+y4,y3+y2)
    inner=y1+y2+y3+y4
    other2=y1*(y1-1)+y2*(y2-1)+y3*(y3-1)+y4*(y4-1)
    mn=np.minimum(y1+y2,y3+y4)
    out=[]; total=0
    for t,w in pair:
        ok=(U<=h-t)&(W<=h-w)
        total+=int(ok.sum())
        base=(h*(h-1)-t*(t-1)-w*(w-1)-other2)//2
        # sum_p min(0,1-h+star_p) >= 2 sum(x)-4h
        lb=base+(t+w+inner)-4*h+np.minimum(0,1-h+np.minimum(mn,t+w))
        ok &= lb<0
        if ok.any():
            n=int(ok.sum())
            out.append(np.column_stack([np.full(n,t,np.int16),y1[ok],y3[ok],y4[ok],y2[ok],np.full(n,w,np.int16)]))
    return total,np.vstack(out) if out else np.empty((0,6),np.int16)

def run(h):
    a=h+2
    total,X=prefilt(h)
    base=h*(h-1)//2-(X*(X-1)//2).sum(1,dtype=np.int16)
    common=np.array([0]*6+[h]*13)
    cache={}; cnt=Counter(); vmax=None; ex=None
    for s,g,mark,cap,key,bounds in bs:
        if key not in cache:
            l,m=key
            p=base+X@np.asarray(l,dtype=np.int16)+m*(1-h)
            neg=p<0
            x=X[neg]
            cache[key]=x,p[neg],x@A.astype(np.int16).T
        x,p,y=cache[key]
        if not len(x): continue
        ub=common.copy()
        for j,d,z in bounds:
            if j<0:
                if d*h+z<0: break
            else: ub[j]=min(ub[j],d*h+z)
        else:
            ids=np.flatnonzero(ub<common)
            ok=np.all(y[:,ids]<=ub[ids],axis=1)
            if not ok.any(): continue
            x,p=x[ok],p[ok]
            cnt["projected"]+=len(x)
            b,c=heights(h,x,s,g,mark)
            cs=c[:,above].sum(2)
            b[:,ext]=np.maximum(b[:,ext],(cs[:,ext]-a+1)//2)
            delta=a+2*b-cs
            assert np.all(delta>=0) and np.all(b[:,ext]<=cap[ext])
            valid=np.ones(len(x),bool)
            for slack in pack(h,b,c): valid &= np.all(slack>=0,axis=1)
            if not valid.any(): continue
            b,c,delta,p=b[valid],c[valid],delta[valid],p[valid]
            cnt["least b passes packing"]+=len(b)
            V=a**3-(c**3).sum(1)+(2*b**3-3*delta*b**2).sum(1)
            P=(a-1)*(a-2)*(a-3)//6-(c*(c-1)*(c-2)//6).sum(1)+((1-delta)*(b*(b-1)//2)+2*(b*(b-1)*(b-2)//6)).sum(1)
            assert np.array_equal(P,p)
            vmax=int(V.max()) if vmax is None else max(vmax,int(V.max()))
            cnt["also big"]+=int((V>0).sum())
            if (V>0).any() and ex is None:
                j=np.flatnonzero(V>0)[0]; ex=(int(p[j]),int(V[j]),b[j].tolist(),c[j].tolist())
    return total,len(X),dict(cnt),vmax,ex
t=monotonic()
print("branches",len(bs),"constraint groups",sorted(groups),flush=True)
for h in range(9,26):
    print("h, profiles, after universal bound, negative counts, max V, candidate, seconds:",
          h,*run(h),round(monotonic()-t,1),flush=True)
```
