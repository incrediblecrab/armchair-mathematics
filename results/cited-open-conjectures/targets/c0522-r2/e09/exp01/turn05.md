```python
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import gzip, hashlib, threading
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# One local instance covers both remaining orders. A K55-e plant uses
# 24 edges, leaving <= 10*7-2*24 = 22 incidences to the outside.
# At orders 22 and 24 there are at least 12 outside vertices, so some
# y sees <=1 planted vertex. Swap shores so y sees none of B. Pad to
# 24 with isolated vertices: only the eight regular-root holes at y
# will be required, and their original witnesses survive padding.
start=monotonic()
n=24; V=tuple(range(n)); y=10
A=tuple(range(5)); B=tuple(range(5,10))
regular=A[:-1]+B[:-1]
F=((3,7),(5,5),(1,1,7),(1,3,5),(3,3,3),(1,1,1,5),
   (1,1,3,3),(1,1,1,1,3),(1,1,1,1,1,1))
pos={(a,b) for a in A for b in B}-{(4,9)}
# A regular A-neighbor of y, if any, can be labeled 0. At most seven
# neighbors outside the plant can be labeled among 11,...,17.
neg={(4,9)}|{tuple(sorted((y,z))) for z in (*B,1,2,3,*range(18,24))}
D=(0,4,*range(11,18))
P=IDPool(); T=P.id(); cs=[[T]]
def add(c):
    q=set(c)
    if T not in q and not any(-l in q for l in q):
        cs.append(sorted(q-{-T},key=lambda l:(abs(l),l)))
def edge(i,j):
    assert i!=j
    p=tuple(sorted((i,j)))
    return T if p in pos else -T if p in neg else P.id(('e',*p))
def atleast(ls,k,h):
    ls=list(ls); k-=ls.count(T)
    ls=[l for l in ls if abs(l)!=T]
    if k<=0: return
    if len(ls)<k: add([-h]); return
    if k==1: add([-h]+ls); return
    if len(ls)==k:
        for l in ls: add([-h,l])
        return
    for c in CardEnc.atleast(ls,k,vpool=P,encoding=EncType.seqcounter).clauses:
        add([-h]+c)
@lru_cache(None)
def threshold(q,k):
    h=P.id(); atleast(q,k,h); return h
@lru_cache(None)
def conj(q):
    if -T in q: return -T
    q=tuple(l for l in q if l!=T)
    if not q: return T
    if len(q)==1: return q[0]
    h=P.id()
    for l in q: add([-h,l])
    return h
def AND(*ls): return conj(tuple(sorted(set(ls))))

for i in V: atleast([-edge(i,j) for j in V if i!=j],n-1-7,T)
add([-edge(y,0),-edge(y,4)])
# Sort outside rows by (incidence to y, incidences to A and B).
for i in range(11,n-1):
    prefix=[]
    for z in (y,*A,*B):
        a,b=edge(i,z),edge(i+1,z)
        if a==b: continue
        add([-l for l in prefix]+[a,-b])
        h=P.id(); add([-a,-b,h]); add([a,b,h]); prefix.append(h)

# (3,7) witnesses have already been excluded. A (5,5) witness for
# regular x against y is also impossible: of the four other vertices
# on y's side, >=2 are in the planted shore opposite x, >=1 regular.
# This regular vertex would need its five planted neighbors plus >=3
# new ones on x's side, because y sees <=1 vertex of the plant.
assert 4-(7-5)>=2 and 5+4-1>7
modes=set()
for f in F[2:]:
    part=tuple(i for i,s in enumerate(f) for _ in range(s))
    for i in range(len(f)):
        for j in range(len(f)):
            if i==j: continue
            u,v=part.index(i),part.index(j)
            N=[set() for _ in part]
            for a,b in combinations(range(len(part)),2):
                if part[a]!=part[b] and {a,b}!={u,v}:
                    N[a].add(b); N[b].add(a)
            if max(map(len,N))>7: continue
            r=tuple(f[h] for h in range(len(f)) if h not in (i,j))
            assert len(N[u]&N[v])==sum(r)>=2
            assert set(range(len(part)))-{u,v} <= N[u]|N[v]
            if sum(r)==2:
                for z in N[u]&N[v]:
                    assert N[z]==set(range(len(part)))-{z} and len(N[z])==7
            modes.add((f[i],f[j],r))
modes=sorted(modes)

@lru_cache(None)
def twin(u,v):
    h=P.id(); add([-h,edge(u,v)])
    for z in V:
        if z in (u,v): continue
        a,b=edge(u,z),edge(v,z)
        add([-h,-a,b]); add([-h,a,-b])
    return h

def exact_hole(x,allowed):
    Z=[z for z in V if z not in (x,y)]
    L={}; used={}; bits={}
    for z in Z:
        used[z]=P.id(); bits[z]=[P.id() for _ in range(3)]
        for s in range(6):
            req=([edge(x,z)] if s!=0 else [])+([edge(y,z)] if s!=1 else [])
            if -T in req: continue
            l=P.id(); L[z,s]=l
            for b in req+[used[z]]: add([-l,b])
            for i,b in enumerate(bits[z]): add([-l,b if (s>>i)&1 else -b])
    for u,v in combinations(Z,2):
        stem=[-used[u],-used[v],edge(u,v)]
        for a,b in zip(bits[u],bits[v]):
            add(stem+[a,-b]); add(stem+[-a,b])
    terms=[]
    for a,b,r in allowed:
        req=[]
        for s,k in enumerate((a-1,b-1)+r):
            if k:
                ls=tuple(sorted(l for (z,j),l in L.items() if j==s))
                req.append(threshold(ls,k))
        terms.append(AND(*req))
    add([edge(x,y)]+terms)

for x in regular:
    common={z:AND(edge(x,z),edge(y,z)) for z in D if z!=x}
    h=P.id(); add([edge(x,y),h]); atleast(common.values(),2,h)
    if x in A:
        # x already sees five vertices of B, and y sees none. Hence
        # only a two-common template is possible. Its universal pair
        # is saturated, so has no neighbors outside that witness;
        # every other witness vertex sees x or y.
        opts=[]
        for u,v in combinations(common,2):
            g=P.id(); opts.append(g)
            for l in (common[u],common[v],twin(u,v)): add([-g,l])
            for z in V:
                if z not in (x,y,u,v):
                    add([-g,-edge(u,z),edge(x,z),edge(y,z)])
        add([edge(x,y)]+opts)
        exact_hole(x,[m for m in modes if sum(m[2])==2])
    else:
        exact_hole(x,modes)

out=Path(mkdtemp(prefix="sat-k55-poor-root-",dir=".")).resolve()
print("padded order",n,"roots",regular,"oriented modes",len(modes),
      "vars/clauses",P.top,len(cs),"dir",out,flush=True)
with Glucose4(bootstrap_with=cs,with_proof=True) as sol:
    timer=threading.Timer(max(1,185-(monotonic()-start)),sol.interrupt)
    timer.start()
    try: sat=sol.solve_limited(expect_interrupt=True)
    finally: timer.cancel(); timer.join()
    print("SAT status",sat,"stats",sol.accum_stats(),"seconds",round(monotonic()-start,2),flush=True)
    proof=sol.get_proof() if sat is False else None
    if sat is True:
        val=set(sol.get_model())
        print("local model only:",[p for p in combinations(V,2) if edge(*p) in val],flush=True)

if proof is not None:
    assert proof and proof[-1].strip()=="0"
    with gzip.open(out/"instance.cnf.gz","wt",compresslevel=2) as f:
        f.write(f"p cnf {P.top} {len(cs)}\n")
        for c in cs: f.write(" ".join(map(str,c))+" 0\n")
    with gzip.open(out/"proof.drup.gz","wt",compresslevel=2) as f:
        for line in proof: f.write(line+"\n")
    for p in sorted(out.iterdir()):
        print(p.name,p.stat().st_size,hashlib.sha256(p.read_bytes()).hexdigest())
    # Independent RUP replay; retaining deleted clauses is sound for RUP.
    # No search or learning is requested from the propagation checker.
    checked=0; consistent=True; complete=True
    with Minisat22(bootstrap_with=cs) as check:
        for idx,line in enumerate(proof):
            if line.startswith("d "): continue
            if idx%256==0 and monotonic()-start>273:
                complete=False; break
            c=list(map(int,line.split()))
            assert c.pop()==0
            if consistent:
                ok,_=check.propagate(assumptions=[-l for l in c])
                if ok:
                    complete=False
                    print("non-RUP at line",idx,"length",len(c),flush=True)
                    break
                consistent=check.add_clause(c,no_return=False)
            checked+=1
    print("proof lines",len(proof),"RUP additions replayed",checked,
          "complete independent replay",complete,"seconds",round(monotonic()-start,2),flush=True)
```
