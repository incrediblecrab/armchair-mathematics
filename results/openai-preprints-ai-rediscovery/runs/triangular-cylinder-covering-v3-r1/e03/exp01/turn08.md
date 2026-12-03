```python
import itertools as it, math, time
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Enrich the 25-axis mesh by directions (p,-p,q,-q) and all their
# permutations. These give many more strip directions in each of the
# three central squares. First test the regular metric. A subset of
# incidence rows gives a LOWER bound, not a purported cover.
E=list(it.combinations(range(4),2))
P=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
slopes=[(2,1),(3,1),(3,2),(4,1),(4,3),(5,2),(5,3)]
def cliparea(t,i,j,k,n):
    a=(i,j); b=(i+1,j); c=(i+1,j+1); d=(i,j+1)
    poly=[a,b,c,d] if t==2 else ([b,c,d] if k else [a,b,d])
    for h,l in ([(1,1),(1,-1)] if t==2 else [(-2,-1),(1,-1),(1,2)]):
        new=[]
        for x,y in zip(poly,poly[1:]+poly[:1]):
            u,v=[n-h*z[0]-l*z[1] for z in (x,y)]
            if u>=0: new.append(x)
            if u*v<0: new.append(tuple((u*y[i]-v*x[i])/(u-v) for i in (0,1)))
        poly=new
    return abs(sum(x[0]*y[1]-x[1]*y[0] for x,y in zip(poly,poly[1:]+poly[:1])))/2

def model(n,N,ns,seed):
    rng=np.random.default_rng(seed)
    X=np.sort(rng.dirichlet(np.ones(4),size=N),axis=1).T*n
    cols=[]; w=[]; typ=[]
    def add(entries,weight,label):
        raw=np.stack(entries,axis=1)
        keys,idx=np.unique(raw,return_inverse=True)
        a=np.array([weight(int(k)) for k in keys])
        assert min(a)>0
        cols.extend((len(w)+idx.reshape(raw.shape)).T)
        w.extend(a); typ.extend([label]*len(a))
    def code(u,v,z):
        i=u.astype(int); j=v.astype(int)
        return (i*(8*n+1)+j)*8+z(u-i,v-j)
    def decode(k):
        return k//8//(8*n+1),k//8%(8*n+1),k%8
    add([code(X[l],X[k],lambda f,g:2*((2*(f+g)).astype(int))+(f>g))
         for k,l in E],lambda k:3*(3 if k%8//2 in (1,2) else 1),0)
    entries=[]
    for (a,b),(c,d) in P:
        x=X[b]-X[a]; y=X[d]-X[c]
        entries.append(code(np.maximum(x,y),np.minimum(x,y),lambda f,g:2*(f>g)+(f+g>1)))
    add(entries,lambda k:6,1)
    entries=[]
    for d in range(4):
        for a in range(4):
            if a==d: continue
            b,c=sorted(set(range(4))-{a,d})
            entries.append(code(X[d],X[c]-X[b],lambda f,g:0))
    add(entries,lambda k:96/math.sqrt(3)*cliparea(2,*decode(k),n),2)
    entries=[]
    for a in range(4):
        b,c,d=sorted(set(range(4))-{a})
        entries.append(code(X[d]-X[c],X[c]-X[b],lambda f,g:(f+g>1).astype(int)))
    add(entries,lambda k:96/math.sqrt(6)*cliparea(3,*decode(k),n),3)
    for s,(p,q) in enumerate(slopes[:ns]):
        entries=[]
        for A,B in P:
            for (a,b),(c,d) in [(A,B),(B,A)]:
                t=X[a]+X[b]; x=X[b]-X[a]; y=X[d]-X[c]
                for sign in (-1,1):
                    entries.append(code(t,np.abs(q*x+sign*p*y),lambda f,g:0))
        def obweight(k):
            i,j,_=decode(k)
            hi=p*n+(q-p)*i-j
            lo=hi-(p-q)
            # Antiderivative of clamp(v,0,1) at an integral v.
            def ant(v): return max(0,v-.5)
            area=(ant(hi)-ant(lo))/(p-q)
            return 48*area/math.hypot(p,q)
        add(entries,obweight,4+s)
    inc=np.unique(np.stack(cols,axis=1),axis=0)
    A=sparse.coo_matrix((np.ones(inc.size),(np.repeat(np.arange(len(inc)),inc.shape[1]),inc.ravel())),
                        shape=(len(inc),len(w))).tocsr()
    return A,np.array(w),np.array(typ)
st=time.monotonic()
for n,N,ns in [(4,12000,7),(6,24000,3),(6,40000,7),(8,44000,3),(10,60000,3),
               (12,80000,3),(16,100000,1)]:
    A,w,typ=model(n,N,ns,173)
    # Row generation keeps the initial LP small. Every iterated optimum
    # already lower-bounds the full fractional optimum for these tiles.
    rng=np.random.default_rng(42)
    rows=rng.choice(A.shape[0],min(1000,A.shape[0]),replace=False)
    for step in range(14):
        r=linprog(w,A_ub=-A[rows],b_ub=-np.ones(len(rows)),bounds=(0,None),
                  method="highs",options={"time_limit":16})
        if not r.success:
            print("LP stopped",r.message,flush=True); break
        viol=np.maximum(0,1-A@r.x)
        bad=np.flatnonzero(viol>1e-7)
        if not len(bad) or r.fun/n**2>1-1e-8: break
        sel=rng.choice(bad,min(1600,len(bad)),replace=False,p=viol[bad]/sum(viol[bad]))
        rows=np.union1d(rows,sel)
    if r.success:
        print("n,N,slopes",n,N,ns,"shape",A.shape,"active",len(rows),
              "LP lower bound",round(r.fun/n**2,10),
              "cost by type",np.round(np.bincount(typ,weights=w*r.x)/n**2,5),
              "violated sampled rows",len(bad),"sec",round(time.monotonic()-st,1),flush=True)
    if time.monotonic()-st>180: break
```
