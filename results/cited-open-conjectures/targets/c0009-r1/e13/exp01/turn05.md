```python
from functools import lru_cache
from collections import Counter
from itertools import accumulate
import time
from pysat.solvers import Solver

# A column u of the first interior clique has boundary blue neighborhood
# X_u. A column v of the last interior clique has neighborhood Y_v. If
# u reaches v, X_u x Y_v must be red. In particular g(X_u)+|Y_v|<=k.
# Therefore {u:g(X_u)>=s} cannot reach {v:|Y_v|>=k+1-s}.
# Measure these two sets from the OUTSIDE of the remaining interior interval.
class CNF:
    def __init__(self):
        self.n=1
        self.cl=[[1]]
        self.cache={}
    def new(self):
        self.n+=1
        return self.n
    def add(self,*c):
        if 1 not in c: self.cl.append([v for v in c if v!=-1])
    def op(self,is_and,X):
        X=set(X)
        ident=1 if is_and else -1
        if -ident in X or any(-v in X for v in X): return -ident
        X.discard(ident)
        if not X:return ident
        if len(X)==1:return next(iter(X))
        t=self.new()
        if is_and:
            for x in X:self.add(-t,x)
            self.add(t,*(-x for x in X))
        else:
            for x in X:self.add(t,-x)
            self.add(-t,*X)
        return t
    def gate(self,x,y,z):
        return self.op(False,(x,self.op(True,(y,z))))
    def card(self,W,s):
        if s<=0:return 1
        if len(W)<s:return -1
        key=(W,s)
        if key not in self.cache:
            self.cache[key]=self.gate(self.card(W[:-1],s),W[-1],self.card(W[:-1],s-1))
        return self.cache[key]
    def gain(self,k,W,s):
        # Cardinality lower bound, or a marked prefix permitting a long
        # staircase and a monochromatic tail entirely in this clique.
        terms=[self.card(W,s)]
        for t in range(1,min(k+1-s,len(W))+1):
            n=min(len(W),len(W)-k+2*t-1)
            if t<=n:
                terms.append(self.card(W[:n],t))
        return self.op(False,terms)

def boundary(k,l,d):
    L,U=k-l,k-d
    f=CNF()
    E=[[f.new() for u in range(U)] for x in range(L)]
    @lru_cache(None)
    def path(i,j,s,r):
        if j-i+1<s:return -1
        if s==1 or j<L or i>=L:return 1
        red=-E[i][j-L]
        if r:return f.gate(path(i+1,j,s,1),red,path(i,j-1,s-1,0))
        return f.gate(path(i,j-1,s,0),red,path(i+1,j,s-1,1))
    for v in range(L+U):
        f.add(-path(v,L+U-1,k+1,0)); f.add(-path(0,v,k+1,1))
    # If u is the last chosen column after t crossing edges, the whole
    # tail remaining on that side is usable. Add the shortest clauses.
    from itertools import combinations
    for A,B,swap in ((L,U,False),(U,L,True)):
        for t in range(1,6):
            p=(t+2)//2; r=(t+1)//2
            n=min(B if t%2 else A,(B if t%2 else A)+t-k)
            if n<(r if t%2 else p):continue
            for X in combinations(range(A if t%2 else n),p):
                for Y in combinations(range(n if t%2 else B),r):
                    pts=[(X[(h+1)//2],Y[h//2]) for h in range(t)]
                    f.add(*(E[j][U-1-i] if swap else E[i][U-1-j] for i,j in pts))
    W=[tuple(E[x][u] for x in range(L)) for u in range(U)]
    tests={}
    for mode in ('gain','size'):
        for s in range(1,k+1):
            word=tuple(f.gain(k,col,s) if mode=='gain' else f.card(col,s) for col in W)
            tests[mode,s]=[f.gain(k,word,h) for h in range(1,k+1)]
    return f,tests

start=time.monotonic()
def profiles(b):
    def gen(n,t):
        if n==1:yield (t,);return
        for i in range(t+1):
            for z in gen(n-1,t-i):yield (i,)+z
    for z in gen(b,4):
        d=(1+z[0],)+z[1:-1]+(1+z[-1],)
        if d<=d[::-1]:yield d

for k in (11,12):
    values={}
    queries=Counter()
    for l,d1 in sorted({(d[j],d[j+t]) for d in profiles(7) for j,t in ((0,1),(-1,-1))}):
        f,tests=boundary(k,l,d1)
        vals={}
        with Solver(name='cadical195',bootstrap_with=f.cl) as sol:
            for mode in ('gain','size'):
                last=k
                for s in range(1,k+1):
                    lits=tests[mode,s]
                    lo=0;hi=last
                    while lo<hi:
                        mid=(lo+hi+1)//2
                        sol.conf_budget(1800)
                        ans=sol.solve_limited(assumptions=[-lits[mid-1]])
                        queries[str(ans)]+=1
                        if ans is False:lo=mid
                        else:hi=mid-1
                    vals[mode,s]=lo
                    # An unknown is not a certified upper bound. Reset
                    # the search ceiling rather than propagating it.
                    last=k
        values[l,d1]=vals
        print("k,l,d1",k,l,d1,"gain lower bounds",tuple(vals['gain',s] for s in range(1,k+1)),
              "size",tuple(vals['size',s] for s in range(1,k+1)),flush=True)
        if time.monotonic()-start>118*(k-10):break
    for b in (5,6,7):
        excluded=[]
        for d in profiles(b):
            if (d[0],d[1]) not in values or (d[-1],d[-2]) not in values:continue
            A,B=values[d[0],d[1]],values[d[-1],d[-2]]
            bound=k+sum(d[2:-2])
            if any(P['gain',s]+Q['size',k+1-s]>bound
                   for P,Q in ((A,B),(B,A)) for s in range(1,k+1)):
                excluded.append(d)
        print("k,b",k,b,"excluded by independently forced column sets",len(excluded),
              "of",len(list(profiles(b))),"b5 list",excluded if b==5 else "-",flush=True)
    print("queries",dict(queries),"elapsed",round(time.monotonic()-start,1),flush=True)
```
