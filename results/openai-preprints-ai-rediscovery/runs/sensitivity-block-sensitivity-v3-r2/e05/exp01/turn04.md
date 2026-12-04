```python
from itertools import combinations_with_replacement
from collections import defaultdict
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
start=monotonic()

def hist(n,k):
    if not k: yield (n,); return
    for i in range(n+1):
        for t in hist(n-i,k-1): yield (i,)+t

# level 0: just the conditional first-moment budgets at each vertex.
# level 1: also the budget conditional on a specific first edge crossing,
# using a joint labeling distribution on each square but no star variables.
def model(k,m,radius,level,pin):
    H={h for h in hist(m,k) if radius is None or sum(i*v for i,v in enumerate(h))<=radius}
    root=(m,)+(0,)*k
    target=(m-1,)+(0,)*(k-1)+(1,)
    V={}; eq=[]; ub=[]
    def var(t):
        if t not in V: V[t]=len(V)
        return V[t]
    p={h:var(('v',h)) for h in sorted(H)}
    eq.append(([(p[root],1)],0))
    if pin: eq.append(([(p[target],1)],1))
    E={}; S=defaultdict(dict)
    for h in sorted(H):
        for w in range(k):
            if not h[w]: continue
            g=list(h); g[w]-=1; g[w+1]+=1; g=tuple(g)
            if g not in H: continue
            ep=tuple(var(('e',h,w,s)) for s in (0,1))
            E[h,w]=ep; S[h][w,0]=ep; S[g][w+1,1]=ep[::-1]
            eq.append(([(p[g],1),(p[h],-1),(ep[0],-1),(ep[1],1)],0))
    def nbit(w,b): return w if b else k-w
    for h in sorted(H):
        for s in (0,1):
            t=[(p[h],k if s==0 else -k)]
            for (w,b),ep in S[h].items():
                t.append((ep[s],h[w]*nbit(w,b)))
                ub.append(([(ep[s],1),(p[h],1 if s==0 else -1)],1-s))
            ub.append((t,k*(1-s)))
    if level:
        angle={}
        def sq(rest,a,b):
            same=b is None
            hs=[]; ds=[]
            for q in range(4):
                i,j=q&1,q>>1
                g=list(rest)
                if same:
                    w=a+i+j; g[w]+=1; dirs=((w,i),(w,j))
                else:
                    u,w=a+i,b+j; g[u]+=1; g[w]+=1; dirs=((u,i),(w,j))
                g=tuple(g)
                if g not in H: return
                hs.append(g); ds.append(dirs)
            sym=same or a==b
            ps=[]
            for z in range(16):
                if any((h==root and z>>q&1) or
                       (pin and h==target and not (z>>q&1)) for q,h in enumerate(hs)):
                    continue
                tr=(z&9)|((z&2)<<1)|((z&4)>>1)
                ps.append((z,var(('sq',rest,a,b,min(z,tr) if sym else z))))
            eq.append(([(v,1) for z,v in ps],1))
            for q,h in enumerate(hs):
                if q==2 and sym: continue
                eq.append(([(v,1) for z,v in ps if z>>q&1]+[(p[h],-1)],0))
                for s in (0,1):
                    u,t=sorted(ds[q])
                    angle[h,same,u,t,s]=[v for z,v in ps if (z>>q&1)==s and
                                         (z>>(q^1)&1)!=s and (z>>(q^2)&1)!=s]
            for q,e in ((0,0),(0,1),(1,1),(2,0)):
                if sym and (q,e) in ((0,1),(2,0)): continue
                ep=E[hs[q],ds[q][e][0]]
                eq.append(([(v,1) for z,v in ps if z>>q&1 and not (z>>(q^(1<<e))&1)]
                           +[(ep[1],-1)],0))
        for rest in hist(m-1,k):
            for a in range(k-1): sq(rest,a,None)
        for rest in hist(m-2,k):
            for a,b in combinations_with_replacement(range(k),2): sq(rest,a,b)
        for h in sorted(H):
            for (w,b),ep in S[h].items():
                for s in (0,1):
                    terms=[(ep[s],1-k)]
                    for u,c in S[h]:
                        d1,d2=sorted(((w,b),(u,c)))
                        for same in (False,True):
                            n=(nbit(u,c)-(b==c) if w==u else 0) if same else (h[u]-(w==u))*nbit(u,c)
                            if n>0:
                                terms.extend((v,n) for v in angle.get((h,same,d1,d2,s),()))
                    ub.append((terms,0))
    def matrix(rows):
        I=[]; J=[]; X=[]
        for i,(r,b) in enumerate(rows):
            for j,x in r: I.append(i); J.append(j); X.append(x)
        return (coo_matrix((np.array(X,dtype=np.int64),(I,J)),
                           shape=(len(rows),len(V))).tocsr(),
                np.array([b for r,b in rows],dtype=np.int64))
    A,b=matrix(eq); U,d=matrix(ub)
    c=np.zeros(len(V),dtype=np.int64)
    if not pin: c[p[target]]=-1
    return A,b,U,d,c

def run(k,m,r,lev,pin,lim):
    if monotonic()-start>267: return -1
    t=monotonic()
    A,b,U,d,c=model(k,m,r,lev,pin)
    print('case',(k,m,r,lev,pin),'n',len(c),'eq',len(b),'ub',len(d),flush=True)
    tlim=min(lim,277-(monotonic()-start))
    if tlim<1: return -1
    res=linprog(c,A_eq=A,b_eq=b,A_ub=U,b_ub=d,bounds=(0,1),
                method='highs',options={'time_limit':tlim})
    print('status',res.status,'iter',res.nit,'sec',round(monotonic()-t,1),flush=True)
    if res.status: return res.status
    if not pin:
        print('target',-res.fun,flush=True)
        for D in (120,5040,1000000,1000000000):
            y=np.rint(D*res.eqlin.marginals).astype(np.int64)
            z=np.minimum(0,np.rint(D*res.ineqlin.marginals)).astype(np.int64)
            bd=Fraction(-int(b@y+d@z+np.minimum(D*c-A.T@y-U.T@z,0).sum()),D)
            if bd<1:
                print('exact upper',bd,'dual entries',np.count_nonzero(y)+np.count_nonzero(z),flush=True)
                break
    if pin:
        for D in (1,6,24,120,720,5040,27720,360360,232792560):
            x=np.rint(D*res.x).astype(np.int64)
            if np.all(x>=0) and np.all(x<=D) and np.array_equal(A@x,D*b) and np.all(U@x<=D*d):
                print('exact primal, denominator',D,flush=True)
                break
    return 0

for k,m,r,lim in [(2,5,None,5),(3,10,None,10),(4,17,20,12),(4,17,None,20)]:
    if run(k,m,r,0,True,lim)==2: run(k,m,r,0,False,lim)
for k,m,r,lim in [(2,5,4,8),(3,10,10,18),(3,10,12,25),
                  (3,9,12,20),(4,17,10,18),(4,17,14,30),(4,17,17,45),
                  (4,17,20,50)]:
    if run(k,m,r,1,True,lim)==2: run(k,m,r,1,False,lim)
```

