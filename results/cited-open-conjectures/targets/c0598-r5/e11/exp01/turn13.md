```python
from itertools import combinations, permutations
from collections import Counter
from pysat.solvers import Solver
import time

# Glue the four vacancy winners to the rooted switch. If y wins with
# guards s,i,j, shifting j->s->k gives a winning neighbor z at s,i,k.
# When y sees k, y itself is the named contact for the NEW switch;
# if z sees j the reverse edge imposes a switch in the other direction.
# This puts both switches, their replies, and the vacancy quartet in one
# P6-free graph, rather than accepting separate feasible extensions.
S0={
7:[(1,6,12,5),(1,14,12,13)],
31:[(1,2,12,13),(1,6,12,13),(1,14,12,5),(1,14,12,13),(2,6,10,3),
    (2,12,10,11),(2,14,2,9),(2,14,2,11),(2,14,10,11)],
63:[(1,2,12,13),(1,6,8,13),(1,6,12,9),(1,6,12,13),(1,14,4,5),
    (1,14,4,9),(1,14,4,13),(1,14,12,5),(1,14,12,13)]}
oldlive={7:{31},31:{63},63:{31,63}}
E=tuple(combinations(range(4),2)); Q=range(4)
def bits(x):
    while x:
        a=x&-x;yield a.bit_length()-1;x-=a
def rel(b,p):
    return sum(((b>>E.index(tuple(sorted((p[i],p[j])))))&1)<<t for t,(i,j) in enumerate(E))
def tr(m,p):
    return sum(((m>>p[i])&1)<<i for i in Q)
def paths(A,cap):
    out=[]
    def go(p,avail):
        v=p[-1]
        if len(p)==6:
            if p[0]<v:out.append(p)
            return
        rest=avail&~(A[v]|(1<<v))
        for w in bits(A[v]&avail):
            go(p+(w,),rest)
            if len(out)>=cap:return
    for v in range(len(A)):
        go((v,),((1<<len(A))-1)^(1<<v))
        if len(out)>=cap:break
    return out

class SAT:
    def __init__(self,b,f,key,R):
        self.s=Solver(name="g4");self.n=5;self.fixed={}
        self.extra=5000;self.masks={};self.win=[];self.R=R;self.npaths=0
        # 0=i, 1,2,3=old leaves, 4=s. The old set 1,2,3,4 dominates.
        for t,(h,k) in enumerate(E):self.fix(h,k,h!=0 and (b>>t)&1)
        for h in Q:self.fix(h,4,1)
        # 5,6,7 are simultaneous winning replies from i to the three old
        # leaf vacancies, and their mutual edges are specified by f.
        for h in (1,2,3):
            v=self.vertex([1|(1<<h)])
            for l in range(1,h):self.fix(l+4,v,(f>>E.index((l,h)))&1)
        j,x,y,u=key
        self.x=self.vertex([x]);self.y=self.vertex([y]);self.u=self.vertex([u])
        self.fix(self.x,self.y,1);self.fix(self.y,self.u,1);self.fix(self.x,self.u,0)
        self.win.append((j,self.y))
        self.init=(j,x,y,u)
    @staticmethod
    def var(i,j):
        if i>j:i,j=j,i
        assert i!=j
        return 1+j*(j-1)//2+i
    def fix(self,i,j,v):
        k=self.var(i,j);self.s.add_clause([k if v else -k]);self.fixed[k]=bool(v)
    def vertex(self,ms):
        v=self.n;self.n+=1;assert ms
        opts={}
        for m in sorted(set(ms)):
            self.extra+=1;a=self.extra;opts[m]=a
            for i in Q:self.s.add_clause([-a,self.var(i,v)*(1 if m>>i&1 else -1)])
        self.s.add_clause(list(opts.values()))
        self.fix(4,v,0)
        if len(opts)==1:
            m=next(iter(opts))
            for i in Q:self.fix(i,v,m>>i&1)
        self.masks[v]=opts
        return v
    def esc(self,k,x,y):
        # x and y already adjacent. Only require the C6 if x sees k and
        # misses s,i. When inactive, a fresh unrestricted exterior vertex
        # can just duplicate an existing exterior vertex (as a true twin).
        X=self.masks[x];Y=self.masks[y];R=self.R
        active=[m for m in X if not m&1 and m>>k&1]
        if not active:return
        U=set().union(*(R.get((k,m,t),set()) for m in active for t in Y))
        if not U:
            for m in active:self.s.add_clause([-X[m]])
            return
        v=self.vertex(U)
        for m in active:
            self.s.add_clause([-X[m],self.var(y,v)])
            self.s.add_clause([-X[m],-self.var(x,v)])
            for t in Y:
                self.s.add_clause([-X[m],-Y[t]]+[self.masks[v][h] for h in R.get((k,m,t),())])
    def grow(self,j,y):
        children=[]
        for k in (1,2,3):
            if k==j:continue
            X=self.masks[y]
            # Always demand the new winner, even if passing was possible.
            # Its Q mask must be one recorded for k IF the previous vertex
            # sees k; otherwise the unrecorded masks are allowed as well.
            opts={h for h in (2,4,6,8,10,12,14) if not h>>k&1 and
                  any(not m>>k&1 or self.R.get((k,m,h)) for m in X)}
            if not opts:
                self.s.add_clause([]);return []
            z=self.vertex(opts);self.fix(y,z,1)
            self.win.append((k,z));children.append((k,z))
            self.esc(k,y,z)
            self.esc(j,z,y)
        return children
    def finalize(self):
        for k,y in self.win:
            for x,X in self.masks.items():
                if x==y:continue
                for m,lit in X.items():
                    if m&1 or not m>>k&1:continue
                    for t,z in self.masks[y].items():
                        if not self.R.get((k,m,t)):
                            self.s.add_clause([-lit,-z,-self.var(x,y)])
    def solve(self,end):
        while self.s.solve():
            if time.monotonic()>end:return "timeout"
            pos={x for x in self.s.get_model() if 0<x<5000}
            A=[0]*self.n
            for h,k in combinations(range(self.n),2):
                if self.var(h,k) in pos:A[h]|=1<<k;A[k]|=1<<h
            ps=paths(A,80)
            if not ps:return "sat"
            for p in ps:
                self.s.add_clause([self.var(p[h],p[k])*(-1 if k==h+1 else 1)
                      for h,k in combinations(range(6),2) if self.var(p[h],p[k]) not in self.fixed])
            self.npaths+=len(ps)
        return "unsat"

beg=time.monotonic()
for b,ks in S0.items():
    aut=[p for p in permutations(Q) if rel(b,p)==b]
    center_aut=[p for p in aut if p[0]==0]
    i=1 if b==7 else 0
    def allowed(f):
        for p in aut:
            g=rel(f,p)
            if all(g>>E.index(tuple(sorted((i,h))))&1 for h in Q if i!=h):
                if min(rel(g,q) for q in aut if q[i]==i) not in oldlive[b]:return False
        return True
    pool={(key,f) for key in ks for f in range(7,64,8) if allowed(f)}
    print("b",b,"quartet masks",sorted({f for key,f in pool}),"initial pairs",len(pool),flush=True)
    for depth in (1,1,2):
        keys={key for key,f in pool}
        if not keys:break
        R={}
        for j,x,y,u in keys:
            for p in center_aut:R.setdefault((p.index(j),tr(x,p),tr(y,p)),set()).add(tr(u,p))
        left=set();cnt=Counter()
        for key,f in sorted(pool):
            if time.monotonic()>beg+245:left.add((key,f));cnt["untested"]+=1;continue
            M=SAT(b,f,key,R)
            front=[(key[0],M.y)]
            for step in range(depth):front=[z for j,y in front for z in M.grow(j,y)]
            M.finalize()
            result=M.solve(min(beg+245,time.monotonic()+3))
            if result!="unsat":left.add((key,f))
            cnt[result]+=1;cnt["path clauses"]+=M.npaths
            M.s.delete()
        print(" depth",depth,"pairs",len(pool),"->",len(left),"keys",len({k for k,f in left}),
              "counts",dict(cnt),flush=True)
        same=left==pool;pool=left
        if time.monotonic()>beg+245:break
        if same and depth==2:break
    print("surviving (switch,quartet) pairs",b,sorted(pool),flush=True)
```
