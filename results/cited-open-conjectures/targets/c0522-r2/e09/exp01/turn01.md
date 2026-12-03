```python
from itertools import combinations
from functools import lru_cache
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import gzip, hashlib, threading
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# First branch: a nonedge completes a K(3,7). No restrictions on the
# types of witnesses for other holes, or on edges inside the planted parts.
n = 20
V = set(range(n))
F = [(3,7),(5,5),(1,1,7),(1,3,5),(3,3,3),
     (1,1,1,5),(1,1,3,3),(1,1,1,1,3),(1,1,1,1,1,1)]
pairs = list(combinations(range(n),2))
P = IDPool()
def e(i,j):
    return P.id(('edge', min(i,j), max(i,j)))
A, B = set(range(3)), set(range(3,10))
seedhole = (2,9)
pos = {(i,j) for i in A for j in B} - {seedhole}
forced = [{j for j in V if tuple(sorted((i,j))) in pos} for i in range(n)]
neg = {ij for ij in pairs if ij not in pos and
       (ij == seedhole or any(len(forced[i]) == 7 for i in ij))}
clauses = []
def add(c):
    clauses.append(list(c))
def cap(lits, k, gate=None):
    if k >= len(lits):
        return
    cs = [[]] if k < 0 else CardEnc.atmost(lits, k, vpool=P,
                                            encoding=EncType.seqcounter).clauses
    for c in cs:
        add(c if gate is None else [-gate]+c)
for i,j in pairs:
    if (i,j) in pos: add([e(i,j)])
    if (i,j) in neg: add([-e(i,j)])
for i in V:
    cap([e(i,j) for j in V-{i} if tuple(sorted((i,j))) not in pos|neg],
        7-len(forced[i]))

# Lex-order outside vertices by their incidences to the fixed seven-shore.
for u in range(10,n-1):
    prefix = []
    for z in sorted(B):
        a,b = e(u,z),e(u+1,z)
        add([-p for p in prefix]+[a,-b])
        same = P.id()
        add([-a,-b,same]); add([a,b,same])
        prefix.append(same)

def roles():
    out = set()
    for f in F:
        for i in range(len(f)):
            for j in range(len(f)):
                if i == j: continue
                rest = tuple(f[t] for t in range(len(f)) if t not in (i,j))
                # Neither endpoint can rescue any other degree-eight vertex.
                if any(sum(f)-s > 7 for s in rest): continue
                if f[i]>1 and sum(f)-f[i]>7: continue
                if f[j]>1 and sum(f)-f[j]>7: continue
                out.add((f[i], f[j], rest))
    return sorted(out)
orient = roles()

@lru_cache(None)
def split(D, sizes):
    if not sizes: return ((),)
    ans = []
    for S in combinations(D, sizes[0]):
        left = tuple(x for x in D if x not in S)
        ans.extend((S,)+t for t in split(left,sizes[1:]))
    return tuple(ans)

# Exact fixed-neighborhood encoding. Q comprises all witness vertices
# outside x's part except y. The remaining a-1 supporters must each see
# Q and y, but have no requirements among themselves.
def root_constraint(x,y):
    D = tuple(sorted(forced[x]))
    assert len(D)==7 and y not in D
    options = set()
    for a,b,rest in orient:
        for groups in split(D, (b-1,)+rest):
            Q = frozenset(z for g in groups for z in g)
            req = {tuple(sorted((i,j))) for t,g in enumerate(groups)
                   for h in groups[t+1:] for i in g for j in h}
            req.update(tuple(sorted((y,z))) for g in groups[1:] for z in g)
            if req & neg: continue
            nbr = Q|{y}
            S = tuple(z for z in sorted(V-Q-{x,y})
                      if not any(tuple(sorted((z,j))) in neg for j in nbr)
                      and len(forced[z] | nbr)<=7)
            if len(S)<a-1: continue
            bad = False
            for z in nbr:
                fixed = forced[z] | {u if v==z else v for u,v in req if z in (u,v)}
                if len(fixed)+max(0,a-1-len(set(S)&fixed))>7:
                    bad=True; break
            if not bad:
                options.add((tuple(sorted(req-pos)),tuple(sorted(Q)),a-1,S))
    terms = []
    for req,Q,k,S in sorted(options):
        h=P.id(); terms.append(h)
        for i,j in req: add([-h,e(i,j)])
        if k:
            lits=[]
            for z in S:
                t=P.id(); lits.append(t)
                for j in (*Q,y):
                    if tuple(sorted((z,j))) not in pos: add([-t,e(z,j)])
            cap([-t for t in lits],len(lits)-k,h)
    add([e(x,y)]+terms)

for y in sorted(V-B-{0}):
    root_constraint(0,y)

# General hole encoding, introduced only for holes that actually fail.
# Counting lower bounds suffice: discard extra selected vertices per part.
def hole_constraint(x,y):
    L = {}
    Z = sorted(V-{x,y})
    for z in Z:
        for s in range(6):
            if (s!=0 and tuple(sorted((x,z))) in neg or
                s!=1 and tuple(sorted((y,z))) in neg): continue
            l=P.id(); L[z,s]=l
            if s!=0: add([-l,e(x,z)])
            if s!=1: add([-l,e(y,z)])
    used={z:P.id() for z in Z}
    bits={z:[P.id() for _ in range(3)] for z in Z}
    for (z,s),l in L.items():
        add([-l,used[z]])
        for i,b in enumerate(bits[z]): add([-l,b if (s>>i)&1 else -b])
    for u,v in combinations(Z,2):
        stem=[-used[u],-used[v],e(u,v)]
        for a,b in zip(bits[u],bits[v]):
            add(stem+[a,-b]); add(stem+[-a,b])
    terms=[]; thresholds={}
    for a,b,r in orient:
        mode=P.id(); terms.append(mode)
        for s,k in enumerate((a-1,b-1)+r):
            if not k: continue
            if (s,k) not in thresholds:
                t=P.id(); thresholds[s,k]=t
                ls=[l for (z,j),l in L.items() if j==s]
                cap([-l for l in ls],len(ls)-k,t)
            add([-mode,thresholds[s,k]])
    add([e(x,y)]+terms)

# Exact subgraph separator. A part is a set, not an induced independent set.
def findcopy(adj, hole=None):
    def go(sizes, parts):
        taken=set().union(*parts)
        choices=[]
        for i,s in enumerate(sizes):
            need=s-len(parts[i])
            if not need: continue
            domain=V-taken
            for j,part in enumerate(parts):
                if i!=j:
                    for z in part: domain=domain & adj[z]
            domain={z for z in domain if len(adj[z])>=sum(sizes)-s}
            if len(domain)<need: return None
            choices.append((comb(len(domain),need),i,need,sorted(domain)))
        if not choices: return parts
        _,i,k,D=min(choices)
        for T in combinations(D,k):
            p=parts.copy(); p[i]=p[i]|set(T)
            result=go(sizes,p)
            if result is not None: return result
    if hole is None:
        for f in F:
            if max(sum(f)-s for s in f)>max(map(len,adj)): continue
            result=go(f,[set() for _ in f])
            if result is not None: return result
    else:
        x,y=hole
        for a,b,r in orient:
            f=(a,b)+r
            if len(adj[x])<sum(f)-a or len(adj[y])<sum(f)-b: continue
            result=go(f,[{x},{y}]+[set() for _ in r])
            if result is not None: return result

def certify(edges):
    H=[set() for _ in V]
    for i,j in edges: H[i].add(j); H[j].add(i)
    G=[sum(1<<j for j in V-{i}-H[i]) for i in range(n)]
    full=(1<<n)-1
    @lru_cache(None)
    def pm(s):
        if not s: return 1
        b=s&-s; t=s^b; w=G[b.bit_length()-1]&t; ans=0
        while w:
            a=w&-w; w-=a; ans+=pm(t^a)
        return ans
    W={}; bad=0; minpm=None
    for T in combinations(range(n),10):
        s=sum(1<<i for i in T); p=pm(s); q=pm(full^s)
        minpm=p if minpm is None else min(minpm,p)
        if q and not p: bad+=1
        if p and q:
            for i,j in combinations(T,2):
                if (i,j) not in edges and (i,j) not in W and pm(s^(1<<i)^(1<<j))==p:
                    W[i,j]=(s,p,q)
    print("H edges",sorted(edges),"delta",min(g.bit_count() for g in G),
          "min P",minpm,"bad implications",bad,"deletion witnesses",sorted(W.items()),
          flush=True)

start=monotonic(); deadline=start+225
solver=Glucose4(bootstrap_with=clauses,with_proof=True)
added=len(clauses); seen=set(); blocks=0; models=0
print("seed K(3,7)-e, n=20; initial vars/clauses",P.top,added,flush=True)
while monotonic()<deadline:
    timer=threading.Timer(max(.05,deadline-monotonic()),solver.interrupt)
    timer.start()
    try: sat=solver.solve_limited(expect_interrupt=True)
    finally: timer.cancel(); timer.join()
    if sat is None:
        print("TIMEOUT",models,blocks,len(seen),solver.accum_stats(),flush=True); break
    if not sat:
        # Keep the actual CNF and DRUP trace, not just the solver status.
        path=Path(mkdtemp(prefix="sat20-k37-",dir="."))
        with gzip.open(path/"instance.cnf.gz","wt") as f:
            f.write(f"p cnf {P.top} {len(clauses)}\n")
            for c in clauses: f.write(" ".join(map(str,c))+" 0\n")
        proof=solver.get_proof()
        with gzip.open(path/"proof.drup.gz","wt") as f:
            for line in proof: f.write(line+"\n")
        print("UNSAT planted branch only",path,len(clauses),"proof lines",len(proof),
              "last",proof[-1:] if proof else [],"models/F-blocks/hole-encodings",
              (models,blocks,len(seen)),flush=True)
        for file in sorted(path.iterdir()):
            print(file.name,file.stat().st_size,hashlib.sha256(file.read_bytes()).hexdigest())
        break
    models+=1
    val=set(solver.get_model())
    edges={ij for ij in pairs if e(*ij) in val}
    adj=[set() for _ in V]
    for i,j in edges: adj[i].add(j); adj[j].add(i)
    obstruction=findcopy(adj)
    if obstruction is not None:
        cross=[-e(u,v) for i,g in enumerate(obstruction) for h in obstruction[i+1:]
               for u in g for v in h]
        add(cross); blocks+=1
    else:
        failed=[]
        # Prioritize actual holes with both endpoints already near the cap.
        for x,y in sorted(set(pairs)-edges,key=lambda h:-sum(len(adj[z]) for z in h)):
            adj[x].add(y); adj[y].add(x)
            wit=findcopy(adj,(x,y))
            adj[x].remove(y); adj[y].remove(x)
            if wit is None:
                assert (x,y) not in seen and x!=0
                failed.append((x,y))
                if len(failed)==3: break
        if not failed:
            certify(edges); break
        for hole in failed: hole_constraint(*hole); seen.add(hole)
    for c in clauses[added:]: solver.add_clause(c)
    added=len(clauses)
    if models in (1,5,20,100):
        print("models/F-blocks/hole-encodings/clauses",models,blocks,len(seen),added,
              "seconds",round(monotonic()-start,2),flush=True)
else:
    print("TIMEOUT",models,blocks,len(seen),flush=True)
solver.delete()
```
