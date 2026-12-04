```python
from itertools import combinations
from functools import lru_cache
from math import comb
from time import monotonic
import hashlib
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Test the 171-edge equality hypothesis without assuming a twin quotient
# or red maximality. Scan columns left to right, each from inside to outside.
# A is the largest t for an odd blue path of length 2t+1 vertices starting
# at this row; D is the corresponding even-path half-length in this column.
# On a blue cell the simultaneous update is (max(A,D), max(D,A+1)).
# Every blue cell increases the sum of counters by at least one. At 264
# blue cells all row/column capacities must be attained, with no jumps:
# A <= D <= A+1 immediately before every blue update.
class Equality:
    def __init__(self,n,ell):
        assert ell%2
        h=ell//2
        self.n,self.ell=n,ell
        self.top=1
        self.cnf=[[1]]
        self.blue={(i,j):self.var() for i,j in combinations(range(n),2)}
        rowcap=[min(h-1,(n-1-i)//2) for i in range(n)]
        colcap=[min(h,(j+1)//2) for j in range(n)]
        self.cap=sum(rowcap)+sum(colcap)
        assert self.cap==comb(n,2)-comb(n-ell+2,2)

        @lru_cache(None)
        def A(i,j,t):
            if t<=0:return 1
            if t>rowcap[i] or j-i<2*t:return -1
            if t<=rowcap[i]-(n-1-j):return 1
            return self.var()

        @lru_cache(None)
        def D(i,j,t):
            if t<=0:return 1
            if t>colcap[j] or j-i+1<2*t:return -1
            if t<=colcap[j]-i:return 1
            return self.var()

        def update(new,old,edge,other):
            # new <=> old OR (edge AND other)
            self.add(-old,new)
            self.add(-edge,-other,new)
            self.add(-new,old,edge)
            self.add(-new,old,other)

        for j in range(1,n):
            for i in range(j-1,-1,-1):
                e=self.blue[i,j]
                for t in range(1,h+1):
                    a,d=A(i,j-1,t),D(i+1,j,t)
                    u,v=A(i,j,t),D(i,j,t)
                    update(u,a,e,d)
                    update(v,d,e,A(i,j-1,t-1))
                    self.add(-e,-a,d)
                    self.add(-e,-d,A(i,j-1,t-1))
                    self.add(-u,A(i,j,t-1))
                    self.add(-v,D(i,j,t-1))

    def var(self):
        self.top+=1
        return self.top

    def add(self,*lits):
        z=set(lits)
        if 1 in z or any(-v in z for v in z):return
        z.discard(-1)
        self.cnf.append(sorted(z,key=lambda x:(abs(x),x)))

    def atmost(self,lits,bound):
        if bound>=len(lits):return
        enc=CardEnc.atmost(lits=lits,bound=bound,top_id=self.top,encoding=EncType.seqcounter)
        self.top=max(self.top,enc.nv)
        self.cnf.extend(enc.clauses)

    def ramsey(self):
        n,h=self.n,self.ell//2
        for i,j,k in combinations(range(n),3):
            self.add(self.blue[i,j],self.blue[i,k],self.blue[j,k])
        for i in range(n):
            earlier=[-self.blue[j,i] for j in range(i)]
            later=[-self.blue[i,j] for j in range(i+1,n)]
            self.atmost(earlier+later,self.ell-1)
            self.atmost(earlier,max(0,len(earlier)-h))
            self.atmost(later,max(0,len(later)-(h-1)))

def path_edges(s):
    v=[s[i//2] if not i%2 else s[-1-i//2] for i in range(len(s))]
    return [tuple(sorted(e)) for e in zip(v,v[1:])]

for n,ell in ((6,3),(6,5),(7,7)):
    q=Equality(n,ell)
    edges=list(q.blue)
    patterns=[sum(1<<edges.index(e) for e in path_edges(s)) for s in combinations(range(n),ell)]
    direct=set()
    for c in combinations(range(len(edges)),q.cap):
        mask=sum(1<<k for k in c)
        if not any(mask&p==p for p in patterns):direct.add(mask)
    sat=set()
    with Solver(name="cadical195",bootstrap_with=q.cnf) as so:
        while so.solve():
            m=set(so.get_model())
            sat.add(sum(1<<k for k,e in enumerate(edges) if q.blue[e] in m))
            so.add_clause([-x if x in m else x for x in q.blue.values()])
    assert sat==direct
    print("full small-model comparison N,ell,maximum blue,number of colourings:",
          n,ell,q.cap,len(sat),flush=True)

q=Equality(30,13)
ref=[x if j-i<=11 else -x for (i,j),x in q.blue.items()]
with Solver(name="cadical195",bootstrap_with=q.cnf) as so:
    assert so.solve(assumptions=ref)
print("30-vertex band control passes equality automaton; blue capacity",q.cap,flush=True)
q.ramsey()
digest=hashlib.sha256(''.join(' '.join(map(str,c))+' 0\n' for c in q.cnf).encode()).hexdigest()
print("unrestricted equality CNF variables/clauses/clause-stream-sha256:",
      q.top,len(q.cnf),digest,flush=True)
with Solver(name="cadical195",bootstrap_with=q.cnf) as so:
    start=monotonic()
    ans=None
    while ans is None and monotonic()-start<222:
        so.conf_budget(3000)
        ans=so.solve_limited()
    print("all 30-vertex graphs with exactly 171 red edges:",
          {False:"UNSAT",True:"SAT",None:"UNKNOWN"}[ans],"stats",so.accum_stats(),flush=True)
    if ans:
        model=set(so.get_model())
        red={e for e,x in q.blue.items() if x not in model}
        tri=sum((i,j) in red and (j,k) in red and (i,k) in red for i,j,k in combinations(range(30),3))
        b=[[int(i<j and (i,j) not in red) for j in range(30)] for i in range(30)]
        l=r=b
        counts={}
        for s in range(3,14):
            l,r=([[b[i][j]*sum(r[k][j] for k in range(i+1,j)) for j in range(30)] for i in range(30)],
                 [[b[i][j]*sum(l[i][k] for k in range(i+1,j)) for j in range(30)] for i in range(30)])
            counts[s]=sum(map(sum,l))
        assert (len(red),tri,counts[13])==(171,0,0)
        masks=[sum(1<<j for j in range(30) if tuple(sorted((i,j))) in red) for i in range(30)]
        print("WITNESS word 0123456789ABCDEFGHIJKLMNOPQRST; red masks by letter",masks,
              "red/triangles/AP12/AP13",len(red),tri,counts[12],counts[13],flush=True)
```
