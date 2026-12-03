```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from hashlib import sha256
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Exhaust minimal cuts between two disjoint 12-vertex triangle-free
# blocks. Do not assume the minimum anchor K4 respects the two blocks.
# Search <=90 once. Every crossing blue edge hits a private rectangle,
# and neither endpoint can be blue to the remaining vertex p.
start = monotonic()
T = tuple(range(12))
ALL = 4095
pairs = list(combinations(T,2))
reps = [0x116b42fa659d2680,0x55295ebb415c780,0x55295ebbc11c780,
        0x55295ebbc15c780,0x214d296d7a16a740]
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def mask(v): return sum(1<<i for i in v)
def transport(o):
    l=[mask(o[i] for i in bits(m)) for m in range(64)]
    r=[mask(o[i+6] for i in bits(m)) for m in range(64)]
    return [l[m&63]|r[m>>6] for m in range(4096)]

class Type:
    def __init__(self,k,g):
        self.k=k
        G=nx.Graph()
        G.add_nodes_from(T)
        G.add_edges_from(e for i,e in enumerate(pairs) if g>>i&1)
        self.R=R=[mask(G[v]) for v in T]
        self.e=66-G.number_of_edges()
        self.aut=aut=[tuple(d[i] for i in T) for d in
                      nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
        self.orb=[4096]*4096
        self.to_rep=[None]*4096
        for o in aut:
            for m,im in enumerate(transport(o)):
                if im<self.orb[m]:
                    self.orb[m]=im
                    self.to_rep[m]=o
        self.orders=[]
        def rec(seq,left,stab,right,four):
            if not left:
                self.orders.append(seq)
                return
            todo=left
            while todo:
                u=todo&-todo
                v=u.bit_length()-1
                todo &= ~mask({o[v] for o in stab})
                b=mask(t for t,x in enumerate(seq) if not R[v]&(1<<x))
                if four & (b^(b&-b)): continue
                h=right&b
                rec(seq+(v,),left^u,[o for o in stab if o[v]==v],right|b,
                    four|(b&((1<<max(0,h.bit_length()-1))-1)))
        rec((),ALL,aut,0,0)
        sup={m:sum(1<<x for x in range(4096) if x&m==m)
             for m in range(1,4096) if m.bit_count()<=2}
        # Record all order representatives of T+p modulo Aut(T,X),
        # not just whether a mask X admits one such order.
        self.attached={}
        for seq in self.orders:
            bad=[0]*13
            for pos in combinations(T,5):
                Q=tuple(seq[t] for t in pos)
                for role in range(6):
                    a,b,c,d,e,f=Q[:role]+(-1,)+Q[role:]
                    touch=0
                    for u,v in ((a,f),(b,f),(b,e),(c,e),(c,d)):
                        if u<0 or v<0: touch|=1<<max(u,v)
                        elif R[u]>>v&1: break
                    else:
                        for gap in range(pos[role-1]+1 if role else 0,
                                         pos[role]+1 if role<5 else 13):
                            bad[gap]|=sup[touch]
            for gap,x in enumerate(bad):
                for m in bits(((1<<4096)-1)^x):
                    c=self.orb[m]
                    o=self.to_rep[m]
                    self.attached.setdefault(c,[]).append(
                        tuple(o[i] for i in seq[:gap])+(12,)+tuple(o[i] for i in seq[gap:]))
        self.allowed=[c in self.attached for c in self.orb]

class Side:
    def __init__(self,t,X):
        self.t,self.X,self.Z=t,X,ALL^X
        self.code=(t.k,X)
        self.base=[11-r.bit_count()+(X>>i&1) for i,r in enumerate(t.R)]
        self.edges=[(u,v) for u,v in pairs if not X&(1<<u|1<<v) and t.R[u]>>v&1]
        z=self.Z
        covers=[]
        m=z
        while True:
            if all(m&(1<<a|1<<b) for a,b in self.edges): covers.append(m)
            if not m: break
            m=(m-1)&z
        self.tau=min(x.bit_count() for x in covers)
        self.bad=[tuple(bits(m)) for m in range(1,4096) if not m&X and not t.allowed[m]
                  and all(t.allowed[m^(1<<i)] for i in bits(m))]
        self.stab=[o for o in t.aut if mask(o[i] for i in bits(X))==X]
    @lru_cache(None)
    def lb(self,tau):
        d=[max(0,6-v) for v in self.base]
        @lru_cache(None)
        def f(m):
            if not m: return 0
            v=(m&-m).bit_length()-1
            r=m^(1<<v)
            return max([f(r)]+[f(r^(1<<u))+max(0,tau-d[u]-d[v])
                                for u in bits(self.t.R[v]&r)])
        return sum(d)+f(self.Z)

types=[Type(i,g) for i,g in enumerate(reps)]
assert sum(len(t.orders) for t in types)==301
sides=[]
for t in types:
    for X in sorted(t.attached):
        if any(12-t.R[v].bit_count()<6 or not (t.R[v]&~X) for v in bits(X)): continue
        sides.append(Side(t,X))
print("root-free one-side candidates",Counter(s.t.k for s in sides),"seconds",round(monotonic()-start,1),flush=True)

def cut_cnf(A,B,h):
    ids={(u,v):n+1 for n,(u,v) in enumerate((u,v) for u in bits(A.Z) for v in bits(B.Z))}
    n=len(ids); cs=[]
    def card(L,k,atleast):
        nonlocal n
        if (atleast and k<=0) or (not atleast and k>=len(L)): return
        if (atleast and k>len(L)) or (not atleast and k<0):
            cs.append([]); return
        C=(CardEnc.atleast if atleast else CardEnc.atmost)(lits=L,bound=k,top_id=n,encoding=EncType.seqcounter)
        cs.extend(C.clauses); n=max(n,C.nv)
    card(list(ids.values()),h,False)
    for u in bits(A.Z):
        card([ids[u,v] for v in bits(B.Z)],6-A.base[u],True)
        cs.extend([[-ids[u,v] for v in q] for q in B.bad])
    for v in bits(B.Z):
        card([ids[u,v] for u in bits(A.Z)],6-B.base[v],True)
        cs.extend([[-ids[u,v] for u in q] for q in A.bad])
    W=[[] for _ in range(len(ids)+1)]
    for u,x in A.edges:
        for v,y in B.edges:
            rect=[ids[u,v],ids[u,y],ids[x,v],ids[x,y]]
            cs.append(rect)
            for cell in rect:
                n+=1
                W[cell].append(n)
                cs.extend([[-n,-a] for a in rect if a!=cell])
    for c in ids.values(): cs.append([-c]+W[c])
    return cs,ids

def redgraph(A,B,cut):
    R=[0]*25
    for i in T:
        R[i]=A.t.R[i]|(ALL<<12)|((1<<24) if A.Z>>i&1 else 0)
        R[i+12]=(B.t.R[i]<<12)|ALL|((1<<24) if B.Z>>i&1 else 0)
    R[24]=A.Z|(B.Z<<12)
    for i,j in cut:
        R[i]^=1<<(j+12); R[j+12]^=1<<i
    return R
def triangle(R,m):
    while m:
        u=m&-m; m^=u
        z=R[u.bit_length()-1]&m
        if any(R[v]&z for v in bits(z)): return True
    return False
def critical(R):
    return all(triangle(R,R[i]&R[j]) for i,j in combinations(range(25),2) if not R[i]>>j&1)

# Exact joint insertion of a red-to-p crossing endpoint q into T+p.
# A six-set containing q gives a forbidden interval of insertion gaps.
# For each order of T+p, the test below instead inserts q at EVERY gap
# and checks AP6 by the alternating-column/row recurrence.
@lru_cache(None)
def order14(k,X,Y):
    t=types[k]
    S=side_by_code[k,X]
    # Joint graph symmetries need not fix Y at the first stage.
    Ys={mask(o[v] for v in bits(Y)) for o in S.stab}
    blue=[ALL^(t.R[i]|(1<<i))|((1<<12) if X>>i&1 else 0) for i in T]+[X]
    for seq in t.attached[X]:
        bseq=[mask(j for j in range(i) if blue[v]>>seq[j]&1) for i,v in enumerate(seq)]
        for y in Ys:
            yy=mask(i for i,v in enumerate(seq) if y>>v&1)
            for gap in range(14):
                right=four=0
                low=(1<<gap)-1
                q=1<<gap
                for pos in range(14):
                    if pos==gap: b=yy&low
                    elif pos<gap: b=bseq[pos]
                    else:
                        b=bseq[pos-1]
                        b=(b&low)|((b&~low)<<1)|(q if yy>>(pos-1)&1 else 0)
                    if four&(b^(b&-b)): break
                    h=right&b
                    four|=b&((1<<max(0,h.bit_length()-1))-1)
                    right|=b
                else: return True
    return False

side_by_code={s.code:s for s in sides}
Q=[]
for i,A in enumerate(sides):
    for B in sides[i:]:
        pdeg=A.X.bit_count()+B.X.bit_count()
        h=90-A.t.e-B.t.e-pdeg
        if pdeg>=6 and max(A.lb(B.tau),B.lb(A.tau))<=h: Q.append((A,B,h))
print("shape pairs past matching bound",len(Q),"cut budgets",dict(Counter(h for _,_,h in Q)),flush=True)
stats=Counter()
stages=Counter()
outputs=[]
for it,(A,B,h) in enumerate(Q):
    if monotonic()-start>273:
        print("stopped before shape",it,flush=True)
        break
    cs,ids=cut_cnf(A,B,h)
    got=False
    with Solver(name='g4',bootstrap_with=cs) as sol:
        while sol.solve():
            got=True
            model=set(sol.get_model())
            cut=tuple(x for x,v in ids.items() if v in model)
            # Block the complete orbit of the cut under side stabilizers.
            # Blocking supersets is safe: every blue cell has a private rectangle.
            aa={tuple(o[i] for i,j in cut) for o in A.stab}
            bb={tuple(o[j] for i,j in cut) for o in B.stab}
            orbit={tuple(sorted(ids[i,j] for i,j in zip(os,ot))) for os in aa for ot in bb}
            for oc in orbit: sol.add_clause([-x for x in oc])
            e=90-h+len(cut)
            stats[e,'orbits']+=1
            stats[e,'labelled cuts']+=len(orbit)
            R=redgraph(A,B,cut)
            if not critical(R): continue
            stages[e,'fully critical']+=1
            d=[24-r.bit_count() for r in R]
            s=min(sum(d[v] for v in (a,b,c,x)) for a,b in pairs if R[a]>>b&1
                  for c,x in ((c+12,x+12) for c,x in pairs if B.t.R[c]>>x&1)
                  if ((R[a]&R[b]) & (1<<c|1<<x))==(1<<c|1<<x))
            # The preceding test only used K4s disjoint from p. Include
            # all K4s containing it to get the actual minimum anchor sum.
            for a in bits(R[24]):
                for b in bits(R[a]&R[24]&~((1<<(a+1))-1)):
                    for c in bits(R[a]&R[b]&R[24]&~((1<<(b+1))-1)):
                        s=min(s,d[24]+d[a]+d[b]+d[c])
            stages[e,'anchor sum '+str(s)]+=1
            if (e==89 and s not in (27,28)) or (e==90 and s not in (26,27,28)): continue
            alive=True
            for S,adj in [(A,[mask(i for i,j in cut if j==v) for v in T]),
                          (B,[mask(j for i,j in cut if i==v) for v in T])]:
                for Y in set(adj)-{0}:
                    cy=min(mask(o[v] for v in bits(Y)) for o in S.stab)
                    if not order14(S.t.k,S.X,cy):
                        alive=False; break
                if not alive: break
            if alive:
                stages[e,'joint 14-projection']+=1
                outputs.append((A.code,B.code,e,s,cut))
    if got: stats['SAT shapes']+=1
    stats['finished shapes']+=1
print("exact cut totals",dict(stats),"stages",dict(stages),flush=True)
print("14-vertex order projections tested",order14.cache_info(),"surviving orbit sample",outputs[:5])
print("surviving orbit records SHA256",sha256(repr(outputs).encode()).hexdigest(),"seconds",round(monotonic()-start,1))
```
