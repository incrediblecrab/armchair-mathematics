```python
from collections import Counter
from fractions import Fraction
from itertools import product, combinations, islice
from math import lcm, comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
import sympy as sp

# Try to certify whole stars for a fixed denominator-two residue, rather
# than more individual Hilbert bases. All bounds below are on DOUBLED
# rhombus slacks. A branch is discarded only by an exact certificate.
start = monotonic()
prime = 2147483647

def rationals(x):
    fs = [Fraction(float(t)).limit_denominator(100000) for t in x]
    q = lcm(*(t.denominator for t in fs))
    a = [int(q*t) for t in fs]
    assert max([q]+list(map(abs,a))) < 10**11
    return np.array(a,np.int64),q

class Grid:
    def __init__(self,n):
        self.n = n
        pts = [(i,j) for i in range(n+1) for j in range(i+1)]
        def ref(p):
            return {(n,0):(n-1,0),(n,n):(n,n-1)}.get(p,p)
        bd = [p for p in pts if p!=(0,0) and ref(p)==p and
              (p[0]==n or p[1] in (0,p[0]))]
        inside = [p for p in pts if 0<p[1]<p[0]<n]
        self.d,self.B,self.cells = len(inside),len(bd),bd+inside
        self.ix = {p:self.cells.index(ref(p)) for p in pts if p!=(0,0)}
        rows = []
        for u,v in [((1,0),(1,1)),((0,1),(1,1)),((1,0),(0,-1))]:
            for i,j in pts:
                qq = [(i,j),(i+u[0],j+u[1]),(i+v[0],j+v[1]),
                      (i+u[0]+v[0],j+u[1]+v[1])]
                if all(0<=b<=a<=n for a,b in qq):
                    r = [0]*len(self.cells)
                    for w,c in zip(qq,(-1,1,1,-1)):
                        if w!=(0,0): r[self.ix[w]]+=c
                    rows.append(r)
        self.R = np.array(rows,np.int64)
        self.A = self.R[:,self.B:]
        assert np.max((self.A**2).sum(axis=1))<=4 and 2**self.d<prime
    def hive(self,l,t):
        return np.array([sum(l[:i])+sum(sum(row[:j]) for row in t[:i])
                         for i,j in self.cells],np.int64)
    def fromparts(self,b,twice):
        l,m,v = b
        h = [2*(sum(l)+sum(m[:j]) if i==self.n else sum(l[:i]) if j==0
                else sum(v[:i])) for i,j in self.cells[:self.B]]+list(twice)
        return np.array(h,np.int64)
    def parts(self,h):
        def at(i,j):
            return 0 if (i,j)==(0,0) else int(h[self.ix[i,j]])
        n = self.n
        b = (tuple(at(i,0)-at(i-1,0) for i in range(1,n+1)),
             tuple(at(n,j)-at(n,j-1) for j in range(1,n+1)),
             tuple(at(i,i)-at(i-1,i-1) for i in range(1,n+1)))
        assert all(min(a)>=0 and tuple(sorted(a,reverse=True))==a for a in b)
        return b

def tableaux(b):
    l,m,v = b
    m = tuple(x for x in m if x)
    k = len(m)
    def rec(i,u,prev,t):
        if i==len(l):
            if u==m: yield t
            return
        s = v[i]-l[i]
        cap = [min(m[j]-u[j],u[j-1]-u[j] if j else s) for j in range(k)]
        def row(j,left,r):
            if j==k:
                if not left:
                    yield from rec(i+1,tuple(a+x for a,x in zip(u,r)),r,t+(r,))
                return
            hi = min(cap[j],left)
            if i: hi = min(hi,l[i-1]-l[i]+sum(prev[:j])-s+left)
            for x in range(max(0,left-sum(cap[j+1:])),hi+1):
                yield from row(j+1,left-x,r+(x,))
        yield from row(0,s,())
    yield from rec(0,(0,)*k,(),())

def nulltests(A,d):
    E = {}
    for rr in A.tolist():
        r = rr[:]
        for j in range(d):
            a = r[j]%prime
            if not a: continue
            if j not in E:
                inv = pow(a,-1,prime)
                E[j] = [x*inv%prime for x in r]
                break
            for k in range(j+1,d): r[k]=(r[k]-a*E[j][k])%prime
            r[j]=0
    for f in range(d):
        if f in E: continue
        v = [0]*d
        v[f]=1
        for j in sorted(E,reverse=True):
            v[j] = -sum(a*b for a,b in zip(E[j][j+1:],v[j+1:]))%prime
        yield np.array(v,np.int64)

class Corrections:
    def __init__(self,G,p,rad=3):
        self.A = G.A
        self.par = G.A@p%2
        self.known,self.vectors,self.ids,self.gates = [],set(),[],[]
        self.sol = Solver(name="g3")
        ds = [[x for x in range(-rad,rad+1) if (x-i)%2==0] for i in p]
        top = 0
        for dd in ds:
            ids = list(range(top+1,top+len(dd)+1))
            top+=len(dd)
            self.ids.append(dict(zip(dd,ids)))
            self.sol.add_clause(ids)
            for a,b in combinations(ids,2): self.sol.add_clause([-a,-b])
        for i,a in enumerate(G.A):
            jj = np.flatnonzero(a)
            gates = {}
            for xs in product(*(ds[j] for j in jj)):
                need = -sum(int(a[j])*x for j,x in zip(jj,xs))
                if need<=self.par[i]: continue
                if need not in gates:
                    top+=1
                    gates[need]=top
                    self.gates.append((i,need,top))
                self.sol.add_clause([-gates[need]]+[-self.ids[j][x] for j,x in zip(jj,xs)])
    def insert(self,v):
        t = tuple(map(int,v))
        if t in self.vectors: return
        self.vectors.add(t)
        self.known.append(np.maximum(self.par,-self.A@v))
        if all(x in m for m,x in zip(self.ids,t)):
            self.sol.add_clause([-m[x] for m,x in zip(self.ids,t)])
    def get(self,s,L,search):
        poss = [r for r in self.known if np.all(r<=s)]
        if len(poss)<4 and search:
            ass = [g for i,t,g in self.gates if s[i]<t]
            while len(poss)<4 and self.sol.solve(assumptions=ass):
                model = set(self.sol.get_model())
                v = np.array([next(x for x,k in m.items() if k in model) for m in self.ids])
                self.insert(v)
                r = self.known[-1]
                assert np.all(r<=s)
                poss.append(r)
        if len(poss)<4: return None
        # Greedily group corrections requiring the fewest bound increases.
        r = L.copy()
        for _ in range(4):
            j = min(range(len(poss)),key=lambda i:(int(np.sum(poss[i]>r)),
                                                    int(np.maximum(poss[i]-r,0).sum())))
            r = np.maximum(r,poss.pop(j))
        return r

def exact_lp(G,L,U):
    J = np.flatnonzero(U>=0)
    M = np.vstack((-G.R,G.R[J]))
    b = np.r_[-L,U[J]]
    lp = linprog(G.R.sum(axis=0),A_ub=M,b_ub=b,bounds=(None,None),method="highs-ds")
    if lp.success:
        h,q = rationals(lp.x)
        assert np.all(M@h<=q*b)
        return h,q
    assert lp.status==2
    # Farkas certificate for the whole interval of possible slacks.
    dl = linprog(b,A_eq=np.vstack((M.T,np.ones(len(b)))),
                 b_eq=np.r_[np.zeros(M.shape[1]),1],bounds=(0,None),method="highs-ds")
    assert dl.success
    y,q = rationals(dl.x)
    assert min(y)>=0 and not np.any(M.T@y) and y@b<0
    return None

def hit(G,b,ts):
    h = G.hive(b[0],ts[0])
    sl = [G.R@G.hive(b[0],t) for t in ts]
    T = np.flatnonzero(np.max(sl,axis=0)==0)
    c = G.R[:,:G.B]@h[:G.B]
    while len(T):
        v = G.A[T].sum(axis=0)
        lp = linprog(-v,A_ub=-G.A,b_ub=c,bounds=(None,None),method="highs-ds")
        assert lp.success
        x,q = rationals(lp.x)
        s = q*c+G.A@x
        assert min(s)>=0
        U = T[s[T]==0]
        if len(U)==len(T):
            y,q = rationals(-lp.ineqlin.marginals)
            assert min(y)>=0 and np.array_equal(G.A.T@y,-q*v) and y@c+q*c[T].sum()==0
            break
        T=U
    dim = len(list(nulltests(G.A[T],G.d)))
    I = sum(all(a[i]>0 or i in T for i in range(len(a))) for a in sl)
    print("QUALIFYING",b,"tableaux",ts,"fiber dimension",dim,"I",I,flush=True)
    m=2
    while True:
        f=sum(1 for _ in tableaux(tuple(tuple(m*x for x in a) for a in b)))
        print("dilation",m,f,flush=True)
        if dim==2: assert f==6+I
        if dim<=2 or f>comb(m+2,2): break
        m+=1

def certify(G,T,pnum,seconds):
    deadline = monotonic()+seconds
    p = np.array([(pnum>>j)&1 for j in range(G.d)],np.int64)
    delta = G.A@p%2
    T = np.array([int(i) for i in T if not delta[i] and np.any(G.A[i])],np.int64)
    assert not list(nulltests(G.A[T],G.d))
    co = Corrections(G,p)
    cuts = {}
    def addcut(v):
        # If all these rows have positive slack then the tight rows from the
        # seed cannot contain a vertex basis (Hadamard makes mod-prime exact).
        C = tuple(T[(G.A[T]@v)%prime!=0])
        assert C
        if C not in cuts: cuts[C] = np.array(C,np.int64)
    for j in range(G.d):
        v = np.zeros(G.d,np.int64)
        v[j]=1
        addcut(v)
        for k in range(j):
            for a in (-1,1):
                v[k]=a
                addcut(v)
            v[k]=0
    cutlist = list(cuts.values())
    st = Counter()
    stack = [(delta.copy(),np.full(len(delta),-1,np.int64))]
    def complement(req,L,U):
        # Exact disjoint cover of NOT(slack >= req) using parity steps of 2.
        a = L.copy()
        for i in sorted(np.flatnonzero(req>L),key=lambda j:(U[j]<0,req[j]-L[j],j)):
            w = req[i]-2
            if U[i]>=0 and U[i]<=w:
                stack.append((a,U.copy()))
                return
            u = U.copy()
            u[i]=w
            stack.append((a.copy(),u))
            a[i]=req[i]
    while stack and monotonic()<deadline:
        L,U = stack.pop()
        st["nodes"]+=1
        bad=False
        while True:
            changed=False
            for C in cutlist:
                if np.any(U[C]==0): continue
                choices=C[L[C]==0]
                if not len(choices):
                    bad=True
                    break
                if len(choices)==1:
                    U[choices[0]]=0
                    changed=True
            if bad or not changed: break
        if bad:
            st["rank prune"]+=1
            continue
        if co.get(L,L,False) is not None:
            st["four known"]+=1
            continue
        lp = exact_lp(G,L,U)
        if lp is None:
            st["Farkas"]+=1
            continue
        h,q = lp
        sl = G.R@h
        floor = delta+2*((sl-q*delta)//(2*q))
        req = co.get(floor,L,True)
        if req is not None:
            st["four corrections"]+=1
            complement(req,L,U)
            continue
        Z = T[sl[T]==0]
        N = list(nulltests(G.A[Z],G.d))
        if N:
            for v in N: addcut(v)
            if len(cutlist)!=len(cuts): cutlist=list(cuts.values())
            cand = [C for C in cutlist if not np.any(sl[C]==0)]
            C = min(cand,key=lambda C:np.sum(L[C]==0))
            req=L.copy()
            req[C]=np.maximum(req[C],2)
            st["rank split"]+=1
            complement(req,L,U)
            continue
        J = np.flatnonzero(sl!=q*floor)
        if len(J):
            # Split an actual rhombus slack, whose residue is known, not a
            # floating-point coordinate or an assumed bounded boundary size.
            i = min(J,key=lambda j:(floor[j]-L[j],j))
            u=U.copy()
            u[i]=floor[i]
            a=L.copy()
            a[i]=floor[i]+2
            stack.extend([(a,U.copy()),(L.copy(),u)])
            st["parity split"]+=1
            continue
        assert np.all(h%q==0)
        h=h//q
        assert np.all(h[:G.B]%2==0) and np.array_equal(h[G.B:]%2,p)
        b=G.parts(h//2)
        ts=list(islice(tableaux(b),4))
        if len(ts)<4:
            print("actual fractional vertex",b,"doubled interior",h[G.B:].tolist(),
                  "unit count",len(ts),flush=True)
            if len(ts)==3: hit(G,b,ts)
            st["hit"]+=1
            break
        for t in ts:
            w=2*G.hive(b[0],t)-h
            assert not np.any(w[:G.B])
            co.insert(w[G.B:])
        req=co.get(sl//q if False else G.R@h,L,False)
        assert req is not None
        complement(req,L,U)
        st["tableau split"]+=1
    co.sol.delete()
    return not stack and not st["hit"],len(stack),dict(st)

g7,g8=Grid(7),Grid(8)
l=(9,8,8,3,3,2,0)
t=((10,0,0,0),(2,2,0,0),(0,2,2,0),(5,5,1,1),(0,2,0,0),(1,0,3,0),(4,1,0,3))
orig=g7.hive(tuple(2*x for x in l),t)
h7=g7.fromparts(((5,5,4,2,2,2,0),(3,3,3,1),(8,6,5,4,3,2,2)),
                (26,34,37,38,44,45,42,48,51,52,46,52,55,56,56))
h8=g8.fromparts(((4,3,3,1,1,1,0,0),(5,3,3,2),(5,5,5,4,3,2,1,1)),
                (18,24,28,30,34,37,32,38,41,44,34,40,45,48,48,36,42,47,50,50,50))
masks=[6504,544,6984,8480,14408,16896,16928,23368,23400,24576,24864,30792,31080]
tests=[("original7",g7,orig,p,14) for p in masks]
tests[1:1]=[("four7",g7,h7,4388,28),("four8",g8,h8,135456,32)]
for name,G,h,p,budget in tests:
    if monotonic()-start>257: break
    sl=G.R@h
    assert min(sl)>=0
    tm=monotonic()
    ans=certify(G,np.flatnonzero(sl==0),p,min(budget,260-(tm-start)))
    print(name,"parity",p,"exhausted / pending / certificates",ans,
          "seconds",round(monotonic()-tm,2),flush=True)
```
