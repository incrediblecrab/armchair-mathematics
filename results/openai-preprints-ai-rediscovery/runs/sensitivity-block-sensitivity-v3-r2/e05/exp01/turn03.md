```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

start = monotonic()

def hist(n,k):
    if k == 0:
        yield (n,)
    else:
        for i in range(n+1):
            for r in hist(n-i,k-1):
                yield (i,)+r

def build(k,m,radius=None,active=None,pin=True):
    H = {h for h in hist(m,k)
         if (radius is None or sum(i*n for i,n in enumerate(h)) <= radius)
         and (active is None or m-h[0] <= active)}
    root = (m,)+(0,)*k
    target = (m-1,)+(0,)*(k-1)+(1,)
    assert target in H
    def allowed(h,l):
        return not ((h==root and l==1) or (pin and h==target and l==0))
    V = {}
    rowidx=[]; colidx=[]; coeff=[]; rhs=[]
    def var(key):
        if key not in V: V[key]=len(V)
        return V[key]
    def row(terms,b=0):
        i=len(rhs); rhs.append(b)
        for j,c in terms:
            rowidx.append(i); colidx.append(j); coeff.append(c)
    def pairvar(key):
        return tuple(var(key+(l,)) for l in (0,1))
    v={h:pairvar(('v',h)) for h in sorted(H)}
    for h in sorted(H):
        row([(j,1) for j in v[h]],1)
    E={}; S=defaultdict(dict); T=defaultdict(dict)
    for h in sorted(H):
        for w in range(k):
            if not h[w]: continue
            g=list(h); g[w]-=1; g[w+1]+=1; g=tuple(g)
            if g not in H: continue
            e=pairvar(('edge',h,w))
            E[h,w]=e; S[h][w,0]=e; S[g][w+1,1]=e[::-1]
            row([(v[g][1],1),(v[h][1],-1),(e[0],-1),(e[1],1)])
    def pk(a,b,same):
        return (same,)+tuple(sorted((a,b)))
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
        for p in range(16):
            if not all(allowed(h,(p>>q)&1) for q,h in enumerate(hs)): continue
            t=(p&9) | ((p&2)<<1) | ((p&4)>>1)
            ps.append((p,var(('sq',rest,a,b,min(p,t) if sym else p))))
        row([(j,1) for _,j in ps],1)
        for q,h in enumerate(hs):
            if sym and q==2: continue
            row([(j,1) for p,j in ps if p>>q&1]+[(v[h][1],-1)])
            t=pk(*ds[q],same)
            if t not in T[h]: T[h][t]=pairvar(('angle',h,t))
            for l in (0,1):
                row([(j,1) for p,j in ps if (p>>q&1)==l and
                     (p>>(q^1)&1)!=l and (p>>(q^2)&1)!=l]+[(T[h][t][l],-1)])
        for q,e in ((0,0),(0,1),(1,1),(2,0)):
            if sym and (q,e) in ((0,1),(2,0)): continue
            edge=E[hs[q],ds[q][e][0]]
            row([(j,1) for p,j in ps if (p>>q&1) and not (p>>(q^(1<<e))&1)]
                +[(edge[1],-1)])
    for rest in hist(m-1,k):
        for a in range(k-1): sq(rest,a,None)
    for rest in hist(m-2,k):
        for a,b in combinations_with_replacement(range(k),2): sq(rest,a,b)
    for h in sorted(H):
        weights=[w for w,n in enumerate(h) for _ in range(n)]
        allbits=[(i,(w,b)) for i,w in enumerate(weights)
                 for b in [0]*(k-w)+[1]*w if (w,b) in S[h]]
        def marks(bits):
            yield ()
            for i,t in bits: yield (t,)
            for (i,t),(j,u) in combinations(bits,2):
                z=pk(t,u,i==j)
                if z in T[h]: yield z
        den=Counter(marks(allbits))
        opts=[(w,z,o) for w,n in enumerate(h) if n
              for z in range((k-w if (w,0) in S[h] else 0)+1)
              for o in range((w if (w,1) in S[h] else 0)+1) if 0<z+o<=k]
        def dec(first,left,chosen,used):
            yield chosen
            for i in range(first,len(opts)):
                w,z,o=opts[i]
                if z+o<=left and used[w]<h[w]:
                    used[w]+=1
                    yield from dec(i,left-z-o,chosen+(opts[i],),used)
                    used[w]-=1
        cols=defaultdict(list)
        for d in dec(0,k,(),Counter()):
            cnt=Counter(marks([(i,(w,b)) for i,(w,z,o) in enumerate(d)
                               for b in [0]*z+[1]*o]))
            for l in (0,1):
                if not allowed(h,l): continue
                j=var(('star',h,l,d))
                for t,n in cnt.items(): cols[l,t].append((j,n))
        for t,n in den.items():
            moment=v[h] if not t else S[h][t[0]] if len(t)==1 else T[h][t]
            for l in (0,1):
                row(cols[l,t]+[(moment[l],-n)])
    A=coo_matrix((np.array(coeff,dtype=np.int64),(rowidx,colidx)),
                 shape=(len(rhs),len(V))).tocsr()
    c=np.zeros(len(V),dtype=np.int64)
    if not pin: c[v[target][1]]=-1
    return len(H),A,np.array(rhs,dtype=np.int64),c

def run(k,m,radius,active,pin,limit,method='highs-ds'):
    t=monotonic()
    n,A,b,c=build(k,m,radius,active,pin)
    print('case',(k,m,radius,active,pin),'centers',n,'matrix',A.shape,A.nnz,flush=True)
    timeleft=min(limit,277-(monotonic()-start))
    if timeleft<1: return 1
    r=linprog(c,A_eq=A,b_eq=b,bounds=(0,1),method=method,
              options={'time_limit':timeleft})
    print('status',r.status,'iter',r.nit,'seconds',round(monotonic()-t,1),flush=True)
    if not r.success: return r.status
    if not pin:
        print('target',-r.fun,flush=True)
        for D in (24,120,720,5040,100000,10000000):
            y=np.rint(D*r.eqlin.marginals).astype(np.int64)
            bound=Fraction(-int(b@y+np.minimum(D*c-A.T@y,0).sum()),D)
            if bound<1:
                print('exact upper bound',bound,'dual scale',D,
                      'dual support',np.count_nonzero(y),flush=True)
                break
    for D in (1,2,6,12,24,60,120,360,720,2520,5040,27720,360360,232792560):
        x=np.rint(D*r.x).astype(np.int64)
        if np.all(x>=0) and np.all(x<=D) and np.array_equal(A@x,D*b):
            print('rational feasible, denominator',D,'support',np.count_nonzero(x),
                  'objective',Fraction(-int(c@x),D),flush=True)
            break
    else:
        print('no small common denominator found',flush=True)
    return 0

run(2,3,None,None,True,5)
for radius in range(2,11):
    if run(2,5,radius,None,True,6)==2:
        run(2,5,radius,None,False,12)
        break
for radius,active,limit in [(4,None,8),(6,None,18),(8,None,30),
                            (None,3,28),(10,None,40),(None,None,100)]:
    status=run(3,10,radius,active,True,limit)
    if status==2:
        run(3,10,radius,active,False,70)
        break
    if monotonic()-start>267: break
```
