```python
from itertools import combinations as C, permutations, product
from collections import Counter
import numpy as np

# Self-contained: do not rely on files from another run.
E = list(C(range(4), 2))
F = [[f for f in E if f[0]^f[1] == e[0]^e[1]] for e in E]
stars = [[i for i,e in enumerate(E) if p in e] for p in range(4)]
pairs = [[0,5],[1,4],[2,3]]
edges = list(C(range(8),2))
planes = [tuple(range(4)),tuple(range(4,8))] + [
    e+tuple(4+q for q in f) for i,e in enumerate(E) for f in F[i]]
inc = np.array([[set(e)<=set(H) for H in planes] for e in edges],dtype=int)
il = [edges.index(e) for e in E]
ol = [edges.index((4+p,4+q)) for p,q in E]
tl = {(p,q):edges.index((p,4+q)) for p,q in product(range(4),repeat=2)}
st = np.array([[p in e and set(e)<=set(H) for e in edges]
               for H in planes for p in H],dtype=int)
dis = np.array([[e==u or e==v for e in edges] for H in planes
                for u,v in C(list(C(H,2)),2) if not set(u)&set(v)],dtype=int)
acts = []
for pi in permutations(range(4)):
    for t in range(4):
        rows = []
        for i,e in enumerate(E):
            j = E.index(tuple(sorted(pi[u] for u in e)))
            flip = F[j].index(tuple(sorted(pi[q]^t for q in F[i][0])))
            rows.append((j,flip))
        acts.append(rows)
def image(s,act):
    out = [None]*6
    for v,(j,f) in zip(s,act): out[j] = v[::-1] if f else v
    return tuple(out)
def allbranches():
    seen=set()
    for s in product([(0,0),(0,1),(1,0),(1,1),(2,0),(0,2)],repeat=6):
        if s in seen: continue
        seen.update(image(s,act) for act in acts)
        k = [[s[i][int(q not in F[i][0])] for q in range(4)] for i in range(6)]
        T = [(p,q) for p,q in product(range(4),repeat=2) if all(k[i][q]==2 for i in stars[p])]
        O = [f for f in E if all(k[i][f[0]]==2 for i in range(6) if f in F[i])]
        for bits in product(range(2),repeat=len(T)):
            tr = [u for u,b in zip(T,bits) if b]
            for o in [None]+O:
                lin = np.array([-int(2 in v) for v in s])
                mark = [tl[u] for u in tr]
                for p,q in tr: lin[stars[p]] += 1
                if o:
                    mark.append(ol[E.index(o)])
                    lin[[i for i in range(6) if o in F[i]]] += 1
                for g in ([2] if o else range(3)):
                    yield np.ravel(s),g,mark,(tuple(map(int,lin)),len(mark))
branches=list(allbranches())

def profiles(h):
    rows=[]
    def visit(x):
        i=len(x)
        if i==6:
            rows.append(x); return
        ub=min(h-sum(x[j] for j in G if j<i) for G in stars+pairs if i in G)
        for t in range(ub+1): visit(x+(t,))
    visit(())
    return np.array(rows,dtype=int)

# Dual vertices for the point-to-E interval. The translated Fano lines
# have the same ordering at every point if indexed by XOR differences.
fl=[(i,j,i^j) for i,j in C(range(1,8),2) if i^j>j]
N=np.array([[i in L for L in fl] for i in range(1,8)],dtype=int)
def dual_vertices():
    out=set()
    for k in range(1,8):
        for cols in C(range(7),k):
            for rows in C(range(7),k):
                M=N[np.ix_(rows,cols)]
                d=abs(round(np.linalg.det(M)))
                if not d: continue
                u=np.rint(d*np.linalg.solve(M,np.ones(k))).astype(int)
                assert np.all(M@u==d)
                if min(u)<=0 or max(N[:,cols]@u)>d: continue
                v=np.zeros(7,dtype=int); v[list(cols)]=u
                g=int(np.gcd.reduce([d,*u]))
                out.add((*map(int,v//g),d//g))
    z=np.array(sorted(out))
    return z[:,:7],z[:,7]
Z,den=dual_vertices()
plid=np.array([[planes.index(tuple(sorted((p,*(p^j for j in L))))) for L in fl] for p in range(8)])
edid=np.array([[edges.index(tuple(sorted((p,p^j)))) for j in range(1,8)] for p in range(8)])
disjointHP=[(i,j) for i,H in enumerate(planes) for j,e in enumerate(edges) if set(H).isdisjoint(e)]
disjointHH=[(i,j) for (i,H),(j,G) in C(list(enumerate(planes)),2) if set(H).isdisjoint(G)]
print("residual/g/mark branches",len(branches),"nonzero exact Fano dual vertices",len(den),flush=True)

def finite(h):
    a=h+2
    X=profiles(h)
    base=h*(h-1)//2-(X*(X-1)//2).sum(1)
    cache={}; cnt=Counter(); ex=None; best=None; best_after=None
    for s,g,mark,key in branches:
        if key not in cache:
            lin,m=key
            P=base+X@lin+m*(1-h)
            cache[key]=X[P<0],P[P<0]
        x,pp=cache[key]
        if len(x)==0: continue
        c=np.column_stack([np.full(len(x),h),np.full(len(x),g),np.repeat(x,2,axis=1)+s])
        # Do not assume H is tallest. It suffices that its height is a-2.
        b=np.maximum(0,(c@inc.T-a+1)//2)
        b[:,il]=x
        cap=np.ones(28,dtype=int); cap[il]=h; cap[mark]=2
        ok=np.all(b<=cap,axis=1)
        b[:,mark]=2
        delta=a+2*b-c@inc.T
        ok &= np.all(delta>=0,axis=1)
        ok &= np.all(b@st.T<=np.repeat(c,4,axis=1),axis=1)
        ok &= np.all(b@dis.T<=np.repeat(c,3,axis=1),axis=1)
        b,c,delta,pp=b[ok],c[ok],delta[ok],pp[ok]
        cnt["plane/line"]+=len(b)
        if not len(b): continue
        V=a**3-(c**3).sum(1)+(2*b**3-3*delta*b**2).sum(1)
        P=(a-1)*(a-2)*(a-3)//6-(c*(c-1)*(c-2)//6).sum(1)+(
            (1-delta)*(b*(b-1)//2)+2*(b*(b-1)*(b-2)//6)).sum(1)
        assert np.array_equal(P,pp)
        best=max(int(V.max()),best if best is not None else int(V.max()))
        ok=V>0
        cnt["also big"]+=int(ok.sum())
        if not ok.any(): continue
        b,c,V,P=b[ok],c[ok],V[ok],P[ok]
        ok=np.ones(len(b),dtype=bool)
        for i,j in disjointHH: ok &= c[:,i]+c[:,j]<=a
        for i,j in disjointHP: ok &= c[:,i]+b[:,j]<=a
        cnt["global pair packing"]+=int(ok.sum())
        if not ok.any(): continue
        for p in range(8):
            w=b[:,edid[p]]
            t=c[:,plid[p]]-w@N
            Q=a-w.sum(1)
            ok &= (Q>=0)&np.all(t@Z.T<=Q[:,None]*den,axis=1)
            if not ok.any(): break
        cnt["all point intervals"]+=int(ok.sum())
        if ok.any():
            j=np.flatnonzero(ok)[0]
            if ex is None: ex=(int(V[j]),int(P[j]),b[j].tolist(),c[j].tolist())
            best_after=int(V[ok].max()) if best_after is None else max(best_after,int(V[ok].max()))
    return len(X),dict(cnt),best,best_after,ex

for h in range(9):
    print("h, #x, negative-branch counts, max V before bigness, max V surviving, example:",
          h,*finite(h),flush=True)
```
