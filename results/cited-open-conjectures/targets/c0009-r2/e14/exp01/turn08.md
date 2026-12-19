```python
from itertools import combinations
from time import monotonic
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Resolve the 16|16 cut of the closest screened order from turn 5.
# In successively larger domains, fix only a subsequence of one half,
# not the positions of that subsequence. Finish by dropping it entirely.
v0 = [4,0,4,6,1,6,4,6,1,6,3,3,6,3,4,10,3,9,7,10,10,7,5,7,5,7,5,7,5,2,8,5]
G = nx.from_graph6_bytes(b"J@JGirWwdE?")
w = tuple(v0.count(t) for t in range(11))
assert w == (1,2,1,4,4,5,5,5,1,1,3)
start = monotonic()

def certificate(v):
    B = lambda i,j: G.has_edge(v[i],v[j])
    p = [x for i in range(7) for x in (i,13-i)]
    checks = 0
    for c in nx.find_cliques(nx.complement(G)):
        C = [i for i,t in enumerate(v) if t in c]
        if len(C) != 13: continue
        for j in set(range(32)).difference(C):
            s = sorted(C+[j])
            for q in (p,[13-x for x in p]):
                assert any(B(s[a],s[b]) for a,b in zip(q,q[1:]))
                checks += 1
    L,R = {},{}
    for i in reversed(range(32)):
        L[i,i] = R[i,i] = 1
        for j in range(i+1,32):
            x,y = R[i,j-1],L[i+1,j]
            L[i,j],R[i,j] = (y,x) if B(i,j) else (max(y,x+1),max(x,y+1))
    mask = sum(int(B(i,j))<<k for k,(i,j) in enumerate(combinations(range(32),2)))
    tri = sum(B(i,j) and B(i,k) and B(j,k) for i,j,k in combinations(range(32),3))
    assert mask.bit_count()==194 and tri==0
    return max(L.values()),max(R.values()),tri,hex(mask),checks

class Cut:
    def __init__(self,v,cap=13):
        self.v=v
        self.cap=cap
        self.pool=IDPool()
        self.s=Solver(name="cadical195")
        self.true=self.pool.id()
        self.s.add_clause([self.true])
        self.nclauses=1
        self.words={}
        X=self.X=[]
        allowed=self.allowed=[]
        for i in range(32):
            A=sorted(set(v[16*(i//16):16*(i//16+1)]))
            allowed.append(A)
            X.append({t:self.new() for t in A})
            self.add(list(X[i].values()))
            for a,b in combinations(X[i].values(),2):self.add([-a,-b])
        for h in (0,16):
            for t in allowed[h]:
                seq=[X[i][t] for i in range(h,h+16)]
                self.card(seq,v[h:h+16].count(t),True)
        # Reuse unary counts of a type in each prefix. Besides expressing
        # projections exactly, these yield inexpensive order-aware bounds.
        self.count={}
        for h in (0,16):
            for t in allowed[h]:
                for d in range(17):
                    self.count[h,t,d,0]=self.true
                    for k in range(1,v[h:h+16].count(t)+1):
                        key=h,t,d,k
                        if d<k:self.count[key]=-self.true;continue
                        if 16-d<v[h:h+16].count(t)-k+1:
                            self.count[key]=self.true;continue
                        P=self.count[h,t,d-1,k]
                        Q=self.count[h,t,d-1,k-1]
                        x=X[h+d-1][t]
                        z=self.new()
                        self.count[key]=z
                        self.join(z,P,x,Q)
        self.red={}
        for i,j in combinations(range(32),2):
            z=self.red[i,j]=self.new()
            for t in allowed[i]:
                red=[X[j][u] for u in allowed[j] if not G.has_edge(t,u)]
                blue=[X[j][u] for u in allowed[j] if G.has_edge(t,u)]
                self.add([-X[i][t],-z]+red)
                self.add([-X[i][t],z]+blue)
        self.U={}
        for d in range(1,32):
            for i in range(32-d):
                j=i+d
                edge=self.red[i,j]
                for o in (0,1):
                    for k in range(2,min(cap,d+1)+1):
                        self.U[o,i,j,k]=self.new()
                    for k in range(2,min(cap+1,d+1)+1):
                        z=self.rank(o,i,j,k)
                        if o==0:
                            a=self.rank(0,i+1,j,k)
                            b=self.rank(1,i,j-1,k-1)
                        else:
                            a=self.rank(1,i,j-1,k)
                            b=self.rank(0,i+1,j,k-1)
                        self.join(z,a,edge,b)
                        if k>2:self.add([-z,self.rank(o,i,j,k-1)])
        if cap!=13:return
        # Exact boundary deficits and at least one unit per red edge with
        # |x-y| >= 2. Their joint cardinality cannot exceed eight.
        losses=[]
        for i in range(32):
            losses.extend(-self.rank(0,0,i,k) for k in range(2,min(13,i+1)+1))
            losses.extend(-self.rank(1,i,31,k) for k in range(2,min(13,32-i)+1))
        for i,j in combinations(range(32),2):
            if j-i<3:continue
            bad=self.new()
            losses.append(bad)
            for k in range(2,min(12,j-i-1)+1):
                a=self.rank(1,i,j-1,k+1);b=self.rank(0,i+1,j,k)
                c=self.rank(0,i+1,j,k+1);d=self.rank(1,i,j-1,k)
                self.add([-self.red[i,j],-a,b,bad])
                self.add([-self.red[i,j],-c,d,bad])
        self.card(losses,8,False)
        # For a left vertex of type t, use copies of a single type b in
        # the right half and all earlier vertices of a single type a.
        # If t-b and a-b are red, min(2*q,2*p+1) preceding vertices are
        # guaranteed, ending on the right. Reflect for right-half vertices.
        for h in (0,16):
            other=16-h
            for d in range(16):
                i=h+d
                for t in allowed[i]:
                    for b in allowed[other]:
                        if G.has_edge(t,b):continue
                        q=v[other:other+16].count(b)
                        for a in allowed[h]:
                            if G.has_edge(a,b):continue
                            n=v[h:h+16].count(a)
                            for p in range(n+1):
                                if h==0:
                                    test=self.count[h,a,d,p]
                                    r=self.rank(1,i,15,14-min(2*q,2*p+1))
                                else:
                                    test=(-self.count[h,a,d+1,n-p+1] if p else self.true)
                                    r=self.rank(0,16,i,14-min(2*q,2*p+1))
                                self.add([-test,-X[i][t],-r])
    def new(self):return self.pool.id()
    def add(self,C):
        T=self.true
        if T in C:return
        c=list(dict.fromkeys(x for x in C if x!=-T))
        if any(-x in c for x in c):return
        self.s.add_clause(c)
        self.nclauses+=1
    def join(self,z,a,b,c): # z iff a or (b and c)
        self.add([-a,z]);self.add([-b,-c,z])
        self.add([-z,a,b]);self.add([-z,a,c])
    def rank(self,o,i,j,k):
        if k<=1:return self.true
        if k>self.cap or k>j-i+1:return -self.true
        return self.U[o,i,j,k]
    def card(self,lits,bound,equal):
        cnf=(CardEnc.equals if equal else CardEnc.atmost)(
            lits=lits,bound=bound,vpool=self.pool,encoding=EncType.seqcounter)
        for c in cnf.clauses:self.add(c)
    def projection(self,h,types):
        key=h,tuple(sorted(types))
        if key in self.words:return self.words[key]
        seq=[t for t in self.v[h:h+16] if t in types]
        # Counts fix the occurrences uniquely. Require each adjacent pair
        # of distinct successive occurrences to be in the given order.
        prev=None;seen=Counter();guard=self.new()
        for t in seq:
            seen[t]+=1
            if prev is not None and prev!=t:
                for d in range(1,17):
                    self.add([-guard,-self.count[h,t,d,seen[t]],
                              self.count[h,prev,d-1,seen[prev]]])
            prev=t
        self.words[key]=guard
        return guard
    def decode(self):
        M=set(self.s.get_model())
        return [next(t for t,x in row.items() if x in M) for row in self.X]

base=certificate(v0)
print("Rechecked closest:",base[:3],"clique traversal checks",base[-1],flush=True)

# Positive control: lifting the cap by one must admit the actual screened order.
f=Cut(v0,14)
assert f.s.solve(assumptions=[f.X[i][t] for i,t in enumerate(v0)])
assert f.decode()==v0
f.s.delete()
f=Cut(v0)
print("cap-13 cut encoding",f.pool.top,"variables",f.nclauses,"clauses",flush=True)
f.s.set_phases([f.X[i][t] for i,t in enumerate(v0)])
domains=[]
for h in (0,16):
    counts=Counter(v0[h:h+16])
    types=sorted(counts,key=lambda t:(-counts[t],t))
    for k in range(len(types),1,-1):
        kept=types[:k]
        domains.append((sum(counts[t] for t in kept),h,tuple(kept)))
domains.sort(reverse=True)
domains.append((0,0,()))
solved={}
openq=[]
for size,h,ty in domains:
    if monotonic()-start>235:break
    if h in solved and set(solved[h])<=set(ty):continue
    ass=[f.projection(h,ty)] if ty else []
    t=monotonic()
    f.s.conf_budget(18000 if ty else 60000)
    r=f.s.solve_limited(assumptions=ass)
    print("Fixed cut; half",h//16,"projection types",ty,"length",size,
          "status",r,"time",round(monotonic()-t,2),flush=True)
    if r is True:
        v=f.decode()
        cert=certificate(v)
        assert tuple(v.count(t) for t in range(11))==w and max(cert[:2])<=13
        print("COUNTEREXAMPLE",v,"ranks, triangles of 4960, mask, screen checks",cert,flush=True)
        break
    if r is False:
        solved[h]=ty
        if not ty:break
    else:openq.append((h,ty))
else:r=None
print("Weakest certified UNSAT projection for each tested half:",solved,
      "budget-limited queries",len(openq),"elapsed",round(monotonic()-start,1),flush=True)
f.s.delete()
```
