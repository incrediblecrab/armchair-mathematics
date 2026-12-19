```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import itertools, math, time
from collections import Counter, deque
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

class Cylinder:
    def __init__(self, H, V, n):
        p = self.p = len(H)
        assert n >= 3 and n % p == 0
        self.n, self.r = n, n//p
        self.paths, self.core, self.names = [], [], []
        def new(name):
            self.names.append(name)
            return len(self.names)-1
        for i in range(p):
            self.core.append([new((i,'c',j)) for j in range(4)])
            paths = []
            for kind, lengths in [('v', V[i]), ('h', H[i]), ('d', (3,3,3))]:
                for j,L in enumerate(lengths):
                    jj = j + (kind != 'h')
                    ids = [new((i,kind,j,z+1)) for z in range(L-1)]
                    paths.append((kind,j,jj,ids))
            self.paths.append(paths)
        self.D = len(self.names)
        self.adj = [[] for _ in range(4*n)]
        self.typ = [self.core[i%p][j] for i in range(n) for j in range(4)]
        self.fullpaths = []
        for i in range(n):
            for kind,j,jj,ids in self.paths[i%p]:
                a, b = 4*i+j, 4*((i+(kind!='v'))%n)+jj
                chain = [a]
                for h in ids:
                    chain.append(len(self.adj))
                    self.adj.append([])
                    self.typ.append(h)
                chain.append(b)
                for x,y in zip(chain,chain[1:]):
                    self.adj[x].append(y)
                    self.adj[y].append(x)
                self.fullpaths.append(chain)
        assert len(self.adj) == self.D*self.r
        s,t = np.broadcast_arrays(np.arange(16)[:,None],np.arange(16)[None,:])
        F = self.F = np.zeros((p,16,16,self.D),dtype=np.int8)
        bad = self.bad = np.zeros((p,16,16),bool)
        self.ties = []
        for i in range(p):
            for j,h in enumerate(self.core[i]):
                F[i,:,:,h] = (s>>j)&1
            for kind,j,jj,ids in self.paths[i]:
                a = ((s>>j)&1).astype(bool)
                b = ((((s if kind=='v' else t)>>jj)&1)).astype(bool)
                if not ids:
                    bad[i] |= a&b
                elif len(ids)==1:
                    F[i,:,:,ids[0]] = ~a&~b
                else:
                    x,y = ids
                    F[i,:,:,x] = ~a
                    F[i,:,:,y] = a&~b
                    self.ties.append((i,x,y,~a&~b))
    def oddcycle(self):
        best = None
        for v in range(4*self.n):
            root = 2*v
            pre = [-1]*(2*len(self.adj))
            pre[root] = root
            queue = deque([root])
            while queue and pre[root+1]<0:
                u = queue.popleft()
                for z in self.adj[u//2]:
                    h = 2*z + 1-(u&1)
                    if pre[h]<0:
                        pre[h]=u
                        queue.append(h)
            if pre[root+1]>=0:
                seq, h = [], root+1
                while h!=root:
                    seq.append(h//2)
                    h=pre[h]
                if best is None or len(seq)<len(best):
                    best=seq
        return best
    def mwis(self,w):
        w = np.asarray(w,dtype=np.int64)
        F = self.F.copy()
        for i,x,y,mask in self.ties:
            if w[y]>w[x]:
                F[i,:,:,x] -= mask
                F[i,:,:,y] += mask
        S = np.einsum('pabd,d->pab',F,w)
        neg = -2*(self.r*int(w.sum())+1)
        S[self.bad] = neg
        dp=np.full((16,16),neg,dtype=np.int64)
        np.fill_diagonal(dp,0)
        back=[]
        for i in range(self.n):
            T=dp[:,:,None]+S[i%self.p][None,:,:]
            back.append(T.argmax(axis=1))
            dp=T.max(axis=1)
        a=int(dp.diagonal().argmax())
        A=int(dp[a,a])
        h=a
        counts=np.zeros(self.D,dtype=int)
        for i in reversed(range(self.n)):
            j=int(back[i][a,h])
            assert not self.bad[i%self.p,j,h]
            counts+=F[i%self.p,j,h]
            h=j
        assert h==a and int(w@counts)==A
        return A,counts
    def circle(self,g):
        def var(v,c): return 1+v*g+c
        with Solver(name='g3') as sol:
            for v in range(4*self.n):
                sol.add_clause([var(v,c) for c in range(g)])
                for a,b in itertools.combinations(range(g),2):
                    sol.add_clause([-var(v,a),-var(v,b)])
            sol.add_clause([var(0,0)])
            for path in self.fullpaths:
                u,v,L=path[0],path[-1],len(path)-1
                ok={s%g for s in range(-L,L+1,2)}
                for a in range(g):
                    for b in range(g):
                        if (b-a)%g not in ok:
                            sol.add_clause([-var(u,a),-var(v,b)])
            sol.conf_budget(18000)
            if sol.solve_limited() is not True: return None
            model=set(sol.get_model())
        c=[next(a for a in range(g) if var(v,a) in model) for v in range(4*self.n)]
        c += [-1]*(len(self.adj)-len(c))
        for path in self.fullpaths:
            u,v=path[0],path[-1]
            steps=next(s for s in itertools.product((-1,1),repeat=len(path)-1)
                       if (c[u]+sum(s))%g==c[v])
            for x,y,d in zip(path,path[1:],steps):
                if c[y]<0: c[y]=(c[x]+d)%g
                assert (c[y]-c[x]-d)%g==0
        assert all((c[x]-c[y])%g in (1,g-1) for x,N in enumerate(self.adj) for y in N)
        return c

def primitive(x):
    f=[Q(float(a)).limit_denominator(240) for a in x]
    d=math.lcm(*(a.denominator for a in f))
    if d<=10**7 and all(abs(float(a)-b)<1e-8 for a,b in zip(f,x)):
        return np.array([int(a*d) for a in f],dtype=np.int64)
    return np.rint(np.maximum(0,x)*10**7).astype(np.int64)

def optimize(G,cycle,deadline):
    r,D=G.r,G.D
    w0=np.bincount([G.typ[v] for v in cycle],minlength=D)
    A,_=G.mwis(w0)
    lo=Q(r*int(w0.sum()),A)
    for g in dict.fromkeys([len(cycle),5]):
        if g>11: continue
        col=G.circle(g)
        if col is not None:
            hi=Q(g,g//2)
            if hi==lo: return lo,hi,'cycle+transfer',col,w0
            break
    else:
        hi, col = Q(len(G.adj)),None
    C=list(np.eye(D,dtype=int))
    if col is not None:
        for i in range(g):
            colors={(i+2*j)%g for j in range(g//2)}
            C.append(np.bincount([G.typ[v] for v,c in enumerate(col) if c in colors],minlength=D))
    rng=np.random.default_rng(515)
    for _ in range(D):
        _,a=G.mwis(rng.integers(1,9,size=D))
        C.append(a)
    bestw=w0
    for it in range(500):
        if time.monotonic()>deadline: break
        M=np.array(C)
        res=linprog(-np.full(D,r),A_ub=M,b_ub=np.ones(len(M)),method='highs-ds')
        assert res.success
        z=-res.ineqlin.marginals
        # A nonnegative integer combination of the rotated independent sets.
        for mult in [primitive(z),np.rint(np.maximum(0,z)*10**8).astype(np.int64)]:
            cov=int((mult@M).min())
            if cov>0: hi=min(hi,Q(r*int(mult.sum()),cov))
        w=primitive(res.x)
        A,a=G.mwis(w)
        v=Q(r*int(w.sum()),A)
        if v>lo: lo,bestw=v,w.copy()
        assert lo<=hi
        if lo==hi or lo>Q(5,2): break
        if any(np.array_equal(a,b) for b in C):
            w=np.rint(res.x*10**10).astype(np.int64)
            A,a=G.mwis(w)
            v=Q(r*int(w.sum()),A)
            if v>lo: lo,bestw=v,w.copy()
            if any(np.array_equal(a,b) for b in C): break
        C.append(a)
    return lo,hi,'LP+transfer',col,bestw

start=time.monotonic()
end=start+232
H0=[[1]*4 for _ in range(3)]
V0=[[2]*3 for _ in range(3)]
V0[0][1]=3
stats=Counter()
tests=[(n,None) for n in (3,6,9,12,15,18,21)]
for n in (6,9,12):
    for typ,base in [('h',H0),('v',V0)]:
        for i,row in enumerate(base):
            for j,old in enumerate(row):
                for val in (1,2,3):
                    if val!=old: tests.append((n,(typ,i,j,val)))
for n,edit in tests:
    if time.monotonic()>end: break
    H,V=[x[:] for x in H0],[x[:] for x in V0]
    if edit:
        typ,i,j,val=edit
        (H if typ=='h' else V)[i][j]=val
    G=Cylinder(H,V,n)
    cyc=G.oddcycle()
    if cyc is None or len(cyc)<7:
        stats[n,'bipartite' if cyc is None else 'ineligible g='+str(len(cyc))]+=1
        continue
    lo,hi,method,col,w=optimize(G,cyc,min(end,time.monotonic()+(15 if edit is None else 3)))
    stats[n,str(lo),str(hi),method]+=1
    if edit is None:
        print('CONTROL n,order,g,alpha,certified interval,method:',n,len(G.adj),len(cyc),
              G.mwis(np.ones(G.D,dtype=int))[0],lo,hi,method,flush=True)
        if n in (6,9) and col is not None:
            print('core colors by column:',[col[4*i:4*i+4] for i in range(n)],
                  'averaged dual support:',[(G.names[j],int(t)) for j,t in enumerate(w) if t],flush=True)
    if lo>Q(5,2):
        print('CANDIDATE',H,V,n,'weights',list(zip(G.names,map(int,w))),
              'W,A',G.r*int(w.sum()),G.mwis(w)[0],flush=True)
        break
    if hi>Q(5,2) and edit is not None:
        print('unresolved',n,edit,lo,hi,flush=True)
print('counts:',sorted(stats.items(),key=str),'elapsed',round(time.monotonic()-start,1))
```
