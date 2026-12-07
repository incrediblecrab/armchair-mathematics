```python
from itertools import combinations as cb, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
import gzip, json, time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start=time.monotonic()
dest=Path(mkdtemp(prefix="ap6-d17-root12-",dir="."))
print("artifacts",dest,flush=True)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def adj(n,m):
    G=nx.Graph(); G.add_nodes_from(range(n))
    G.add_edges_from(p for i,p in enumerate(cb(range(n),2)) if m>>i&1)
    return G

# Generate regular-red-K4 root templates without the previously reported
# 12-side exclusion. Each root has seven blue neighbours off the root.
perms=list(permutations(range(4)))
ren=[[sum(1<<p[j] for j in bits(t)) for t in range(16)] for p in perms]
def templates():
    ds=[m for m in range(1,16) if m.bit_count()>=2]
    rep=set()
    def go(i,ls,ex):
        if not ex:
            singles=[7-sum(t>>j&1 for t in ls) for j in range(4)]
            if min(singles)<0 or max(singles)>4: return
            a=ls+tuple(1<<j for j,c in enumerate(singles) for _ in range(c))
            if len(a)!=21: return
            rep.add(min(tuple(sorted(p[t] for t in a)) for p in ren))
            return
        for j in range(i,len(ds)):
            v=ds[j]; cost=v.bit_count()-1
            if cost<=ex: go(j,ls+(v,),ex-cost)
    go(0,(),7)
    return sorted(rep)
ts=templates()
sidecounts=Counter()
for t in ts:
    a=max(2+sum(not(m&((1<<i)|(1<<j))) for m in t) for i,j in cb(range(4),2))
    sidecounts[a]+=1
print("raw templates by largest common-red side",sorted(sidecounts.items()),flush=True)

bases=[690332722468341632,690332756827817856,1266793370056771200,
       2399619726634821440,690332756828080000]
# Every model has one of these orders on a 12-side. Generate the ordered
# catalogue afresh; induce the complete list of labelled orders by
# transporting the masks to each base using all actual isomorphisms.
V=range(12); ep=list(cb(V,2)); r={p:1+i for i,p in enumerate(ep)}
clauses=[[-r[p] for p in cb(s,2)] for s in cb(V,3)]
for a,b,c,d,e,f in cb(V,6):
    clauses.append([r[p] for p in ((a,f),(b,f),(b,e),(c,e),(c,d))])
P=IDPool(start_from=67)
for i in V:
    clauses+=CardEnc.atmost(lits=[x for p,x in r.items() if i in p],bound=5,
                            vpool=P,encoding=EncType.seqcounter).clauses
orders=defaultdict(set)
with Solver(name="g4",bootstrap_with=clauses) as sol:
    nm=0
    while sol.solve():
        m=set(sol.get_model()); z=sum(1<<k for k,p in enumerate(ep) if r[p] in m)
        sol.add_clause([-v if v in m else v for v in r.values()]); nm+=1
        Q=adj(12,z)
        for b in bases:
            if b.bit_count()!=z.bit_count(): continue
            iso=nx.algorithms.isomorphism.GraphMatcher(Q,adj(12,b))
            hit=False
            for p in iso.isomorphisms_iter():
                orders[b].add(tuple(p[i] for i in V)); hit=True
            if hit: break
        else: raise AssertionError(z)
assert nm==301
print("labelled admissible 12-orders",[(b,len(orders[b])) for b in bases],flush=True)

@lru_cache(None)
def roots(b,n4,n8,n12):
    G=adj(12,b); out=[]
    au=list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    for i,j in permutations(range(12),2):
        if not G.has_edge(i,j) or min((p[i],p[j]) for p in au)!=(i,j): continue
        ms=tuple(4*int(not G.has_edge(v,i))+8*int(not G.has_edge(v,j))
                 for v in range(12) if v not in (i,j))
        if (ms.count(4),ms.count(8),ms.count(12))==(n4,n8,n12): out.append((i,j))
    return tuple(out)

jobs=set()
for t in ts:
    ma=max(2+sum(not(m&((1<<i)|(1<<j))) for m in t) for i,j in cb(range(4),2))
    if ma!=12: continue
    candidates=[]
    for p in ren:
        u=tuple(sorted(p[m] for m in t))
        if sum(not (m&3) for m in u)!=10: continue
        ls={(b,i,j,tuple(m for m in u if m&3)) for b in bases
            for i,j in roots(b,u.count(4),u.count(8),u.count(12))}
        candidates.append(sorted(ls))
    jobs.update(min(candidates,key=lambda v:(len(v),v)))
jobs=sorted(jobs)
print("rooted 12-side jobs",len(jobs),Counter(b for b,*_ in jobs),flush=True)

class Form:
    def __init__(self):
        self.P=IDPool(); self.one=self.P.id(); self.C=[[self.one]]
    def add(self,*lits):
        u=set(lits)
        if self.one in u or any(-x in u for x in u): return
        u.discard(-self.one)
        self.C.append(sorted(u,key=lambda x:(abs(x),x)))
    def bound(self,ls,k,guard=None):
        ls=list(ls); k-=ls.count(self.one); ls=[x for x in ls if abs(x)!=self.one]
        pre=[] if guard is None else [-guard]
        if k<0: self.add(*pre); return
        if k>=len(ls): return
        if not k:
            for x in ls: self.add(*pre,-x)
            return
        cc=CardEnc.atmost(lits=ls,bound=k,vpool=self.P,encoding=EncType.seqcounter).clauses
        self.C.extend([pre+c for c in cc] if pre else cc)
    def conj(self,ls):
        u=tuple(sorted(set(ls)-{self.one}))
        if -self.one in u: return -self.one
        if not u: return self.one
        if len(u)==1: return u[0]
        b=self.P.id()
        for x in u: self.add(-b,x)
        self.add(b,*[-x for x in u])
        return b

def setup(job):
    bm,c,d,om=job; G=adj(12,bm); n=25; V=range(n)
    I=Form(); one=I.one; B=[[-one]*n for _ in V]
    root=(12,13,c,d); out=[v for v in V if v not in root]
    ms={v:4*int(not G.has_edge(v,c))+8*int(not G.has_edge(v,d)) for v in range(12) if v not in root}
    ms.update(zip(range(14,25),om))
    for i,j in cb(V,2):
        if j<12: b=-one if G.has_edge(i,j) else one
        elif i in root and j in root: b=-one
        elif i in root or j in root:
            a,v=(i,j) if i in root else (j,i)
            b=one if ms[v]>>root.index(a)&1 else -one
        elif ms[i]==ms[j] and ms[i].bit_count()==1: b=one
        else: b=I.P.id()
        B[i][j]=B[j][i]=b
    # Every blue degree is 7+delta. Sum(delta)<=5 is equivalent
    # to e_red>=210. Unary slack variables do not need to be exact:
    # any overestimate only spends more of the available five.
    slack=[]
    for i in V:
        row=[B[i][j] for j in V if j!=i]
        I.bound([-x for x in row],17)
        if i in root: I.bound(row,7); continue
        ds=[I.P.id() for _ in range(5)]
        for x,y in zip(ds,ds[1:]): I.add(x,-y)
        I.bound(row+[-x for x in ds],12)
        slack+=ds
    I.bound(slack,5)
    for u in cb(V,5): I.add(*[B[i][j] for i,j in cb(u,2)])
    # For each known red pair, the common red neighbourhood has size
    # <=12, including all known vertices and all possible cross edges.
    for i,j in cb(V,2):
        if B[i][j]!=-one: continue
        I.bound([I.conj((-B[i][k],-B[j][k])) for k in V if k not in (i,j)],12)
    return I,B

def order(I,B,job):
    bm,c,d,om=job; G=adj(12,bm); one=I.one; n=25; V=range(n)
    lt=[[0]*n for _ in V]
    for i,j in cb(V,2):
        lt[i][j]=I.P.id(); lt[j][i]=-lt[i][j]
    for i,j,k in cb(V,3):
        I.add(-lt[i][j],-lt[j][k],lt[i][k]); I.add(lt[i][j],lt[j][k],-lt[i][k])
    # Inside T quotient by automorphisms fixing the two named roots.
    au=[p for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()
        if p[c]==c and p[d]==d]
    opts=[]
    for o in sorted(orders[bm]):
        if any(tuple(p[v] for v in o)<o for p in au): continue
        z=I.P.id(); opts.append(z)
        for i,j in zip(o,o[1:]): I.add(-z,lt[i][j])
    I.add(*opts)
    for i,j in cb(range(11),2):
        if om[i]==om[j]: I.add(lt[14+i][14+j])
    N=[tuple(j for j in V if i!=j and B[i][j]!=-one) for i in V]
    L={}; S={}
    for i in V:
        for j in N[i]:
            L[i,j]=I.P.id(); S[i,j]=I.P.id()
            for a in N[i]:
                if a==j: continue
                I.add(-B[i][a],-lt[a][j],L[i,j])
                I.add(-B[i][a],-lt[i][a],-lt[a][j],S[i,j])
    for i in V:
        for j in N[i]:
            F=I.P.id()
            for f in N[i]:
                if f!=j: I.add(-B[i][f],-lt[j][f],-L[f,i],F)
            for k in N[j]:
                if k!=i: I.add(-B[i][j],-lt[i][j],-F,-B[j][k],-lt[i][k],-S[k,j])
    return lt

def solve(label,I,B,lt,budget):
    with Solver(name="g4",bootstrap_with=I.C,with_proof=True) as q:
        q.conf_budget(budget); ans=q.solve_limited()
        if ans is None: return "unknown",q.accum_stats()["conflicts"]
        if ans:
            if lt is None: return "partial",0
            m=set(q.get_model()); V=range(25)
            o=sorted(V,key=lambda i:sum(lt[j][i] in m for j in V if i!=j))
            red={p for p in cb(V,2) if B[o[p[0]]][o[p[1]]] not in m}
            k=sum(all(p in red for p in cb(t,2)) for t in cb(V,5))
            ap=sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d))) for a,b,c,d,e,f in cb(V,6))
            assert max(sum(i in p for p in red) for i in V)==17 and k==ap==0
            return "MODEL",(hex(sum(1<<k for k,p in enumerate(cb(V,2)) if p in red)),len(red),k,ap)
        proof=list(q.get_proof() or [])
    if not proof or proof[-1].strip()!="0": proof.append("0")
    adds=0
    with Solver(name="g3",bootstrap_with=I.C) as v:
        for line in proof:
            if line.startswith("d "): continue
            c=list(map(int,line.split())); assert c.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in c]); assert not ok,(label,adds)
            v.add_clause(c); adds+=1
    raw=("\n".join(proof)+"\n").encode()
    dim=("p cnf %d %d\n"%(I.P.top,len(I.C))+"".join(" ".join(map(str,c))+" 0\n" for c in I.C)).encode()
    for ext,buf in (("cnf",dim),("drup",raw)):
        (dest/(label+"."+ext+".gz")).write_bytes(gzip.compress(buf,compresslevel=1,mtime=0))
    return "UNSAT",adds

stats=Counter(); adds=Counter(); pending=[]; done=[]
for ix,job in enumerate(jobs):
    if time.monotonic()-start>255:
        pending+=list(range(ix,len(jobs))); break
    I,B=setup(job)
    u,ud=solve("J%d_u"%ix,I,B,None,1700)
    if u=="UNSAT": status="unordered"; a=ud
    else:
        lt=order(I,B,job); v,a=solve("J%d_o"%ix,I,B,lt,18000)
        if v=="MODEL":
            print("verified 0/53130 and 0/177100",a,flush=True); break
        if v!="UNSAT":
            pending.append(ix); stats["unknown"]+=1; continue
        status="ordered"
    stats[status]+=1; adds[status]+=a; done.append((ix,status,a))
    if (ix+1)%10==0: print("through",ix+1,dict(stats),"elapsed",round(time.monotonic()-start,1),flush=True)
print("12-root outcomes",dict(stats),"checked additions",dict(adds),"unresolved",len(pending),pending,
      "closed manifest",sha256(json.dumps(done,separators=(",",":")).encode()).hexdigest(),
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
