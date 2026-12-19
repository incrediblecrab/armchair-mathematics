```python
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, combinations_with_replacement as cwr, permutations, product
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import gzip, json
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

# Independent enumeration: no marginal degree estimates, histogram products,
# or inversion of AP ranks. Boolean unknowns are just exception incidences.
out = Path(mkdtemp(prefix="mc3-ap14-incidence-certificates-"))
known = [
    ([1,1,1,6,6,6,6,6],[164,84,11,196,162,81,42,25]),
    ([1,1,2,5,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,1,3,4,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,2,2,5,5,6,6,6],[134,81,41,84,42,148,138,97]),
    ([1,2,3,4,5,6,6,6],[134,73,49,50,76,140,146,97])]
def graph(w,rows):
    G = nx.Graph()
    G.add_nodes_from((i,{"weight":m}) for i,m in enumerate(w))
    G.add_edges_from((i,j) for i,j in combinations(range(len(w)),2) if rows[i]>>j&1)
    return G
knownG = [graph(*p) for p in known]
def classify(adj):
    assert len(adj)==33 and sum(x.bit_count() for x in adj)>=420
    for i,row in enumerate(adj):
        assert row.bit_count()<=13
        for j in range(i):
            assert bool(row>>j&1) == (not bool(row & adj[j]))
    parts = defaultdict(list)
    for i,row in enumerate(adj):
        parts[row].append(i)
    groups = list(parts.values())
    w = [len(g) for g in groups]
    rows = [sum(1<<j for j,h in enumerate(groups) if adj[g[0]]>>h[0]&1) for g in groups]
    G = graph(w,rows)
    alpha = max(sum(w[i] for i in c) for c in nx.find_cliques(nx.complement(G)))
    if alpha>13: return 0
    hits = [j+1 for j,H in enumerate(knownG)
            if nx.is_isomorphic(G,H,node_match=lambda a,b:a["weight"]==b["weight"])]
    assert len(hits)==1,(w,rows)
    return hits[0]

def encode(a,d,s,edges):
    q = len(a)
    k = sum(s)
    types = [t for t,m in enumerate(s) for _ in range(m)]
    groups = [[i for i,t in enumerate(types) if t==j] for j in range(5)]
    anchor = {group[0] for group in groups}
    C = [[1]]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*xs):
        if 1 in xs:return
        c = list(dict.fromkeys(x for x in xs if x!=-1))
        if not any(-x in c for x in c):C.append(c)
    gates = {}
    def AND(xs):
        if -1 in xs:return -1
        zs = tuple(sorted(set(x for x in xs if x!=1)))
        if not zs:return 1
        if len(zs)==1:return zs[0]
        if any(-x in zs for x in zs):return -1
        if zs not in gates:
            f = gates[zs] = var()
            for z in zs:add(-f,z)
            add(f,*(-z for z in zs))
        return gates[zs]
    def upper(xs,b):
        nonlocal nv
        b -= xs.count(1)
        vs = [x for x in xs if abs(x)!=1]
        if b<0: add()
        elif b==0:
            for x in vs:add(-x)
        elif b<len(vs):
            enc = CardEnc.atmost(vs,bound=b,top_id=nv,encoding=EncType.seqcounter)
            nv = max(nv,enc.nv)
            C.extend(enc.clauses)

    E = [[-1]*33 for _ in range(33)]
    def put(i,j,v):
        E[i][j] = E[j][i] = v
    X = []
    for x,y in edges:put(k+x,k+y,1)
    for i,t in enumerate(types):
        for x in range(q):
            if i in anchor:v = 1 if a[x]==t else -1
            elif a[x] in ((t-1)%5,(t+1)%5):v = -1
            else:
                v = var()
                X.append(v)
            put(i,k+x,v)
        for x,y in edges:add(-E[i][k+x],-E[i][k+y])

    for group in groups:
        for i,j in zip(group[1:],group[2:]):
            # Sort the nonanchors within each ordinary type by signature mask.
            for x in range(q):
                eq = [AND([E[i][k+y],E[j][k+y]]) for y in range(x+1,q)]
                neq = [AND([-E[i][k+y],-E[j][k+y]]) for y in range(x+1,q)]
                for same in product(*zip(eq,neq)):
                    add(-E[i][k+x],E[j][k+x],*(-v for v in same))

    lost = []
    for i,j in combinations(range(k),2):
        if (types[i]-types[j])%5 not in (1,4):continue
        common = [AND([E[i][k+x],E[j][k+x]]) for x in range(q)]
        edge = AND([-b for b in common])
        put(i,j,edge)
        lost.append(-edge)
    # e(red)=base - lost + (number of incidences at ordinary vertices) + e_exc.
    exc = [E[i][k+x] for i in range(k) for x in range(q)]
    upper(lost,len(lost)+13*q-len(edges)-210)
    upper(lost+[-b for b in exc],len(lost)+len(exc)+len(edges)-210)
    for i in range(33):upper(E[i],13)
    # Maximality for missing ordinary pairs is automatic from the pentagon
    # or the common exception. Impose it directly for all remaining pairs.
    for j in range(k,33):
        for i in range(j):
            if E[i][j]==1:continue
            add(E[i][j],*(AND([E[i][u],E[j][u]]) for u in range(33) if u not in (i,j)))
    return C,nv,X,E

def configurations(z,t):
    q = z+t
    D = 2*z+t-1
    seen = set()
    for single in cwr(range(5),t):
        a = (-1,)*z+single
        for us in cwr(range(5),D):
            d = tuple(us.count(i) for i in range(5))
            h = [13-d[i]-a.count(i) for i in range(5)]
            s = tuple(33-q-h[(i-2)%5]-h[(i+2)%5] for i in range(5))
            assert all(s[(i-1)%5]+s[(i+1)%5]==h[i] for i in range(5))
            if min(s)<1:continue
            edgeset = list(combinations(range(q),2))
            for em in range(1<<len(edgeset)):
                es = tuple(e for j,e in enumerate(edgeset) if em>>j&1)
                if len(es)==3 or any(a[x]==a[y]!=-1 for x,y in es):continue
                key = (a,d,es)
                if key in seen:continue
                for b,sig,p in product(range(5),(-1,1),permutations(range(q))):
                    f = [(b+sig*i)%5 for i in range(5)]
                    aa,dd = [0]*q,[0]*5
                    for i in range(q):aa[p[i]] = -1 if a[i]<0 else f[a[i]]
                    for i in range(5):dd[f[i]] = d[i]
                    ee = tuple(sorted(tuple(sorted((p[x],p[y]))) for x,y in es))
                    seen.add((tuple(aa),tuple(dd),ee))
                yield a,d,s,es

def rup(C,trace):
    with Minisat22(bootstrap_with=C) as S:
        n = 0
        for line in trace:
            if line.startswith("d"):continue
            cl = list(map(int,line.split()))
            assert cl.pop()==0
            ok,_ = S.propagate(assumptions=[-x for x in cl])
            assert not ok,(n,line)
            n += 1
            if not cl:return n
            S.add_clause(cl)
        # Some solvers return no proof lines for an input already unit-inconsistent.
        ok,_ = S.propagate()
        assert not ok
        return n+1

manifest = []
start = monotonic()
print("certificate run",out,flush=True)
for z,t in ((0,1),(1,0),(0,2),(1,1),(0,3)):
    counts = Counter()
    copies = Counter()
    for a,d,s,es in configurations(z,t):
        C,nv,X,E = encode(a,d,s,es)
        counts["anchor_configs"] += 1
        blocks = []
        ids = []
        with Glucose4(bootstrap_with=C) as S:
            while S.solve():
                M = set(S.get_model())
                adj = [sum(1<<j for j,l in enumerate(row) if l in M) for row in E]
                gid = classify(adj)
                ids.append(gid)
                copies[gid] += 1
                block = [-x if x in M else x for x in X]
                blocks.append(block)
                S.add_clause(block)
        C.extend(blocks)
        with Glucose4(bootstrap_with=C,with_proof=True) as S:
            assert not S.solve()
            trace = S.get_proof()
        additions = rup(C,trace)
        if not any(line.strip()=="0" for line in trace):
            trace.append("0")
        cnf = (f"p cnf {nv} {len(C)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in C)).encode()
        proof = ("\n".join(trace)+"\n").encode()
        j = len(manifest)
        for suf,buf in (("cnf",cnf),("drup",proof)):
            (out/f"{j:03}.{suf}.gz").write_bytes(gzip.compress(buf,compresslevel=1,mtime=0))
        manifest.append([a,d,s,es,ids,blocks,additions,sha256(cnf).hexdigest(),sha256(proof).hexdigest()])
        counts["exhaustion_RUP"] += additions
    print("exceptions",(z,t),dict(counts),"model classes (0 means alpha>13)",dict(sorted(copies.items())),
          "elapsed",round(monotonic()-start,2),flush=True)
buf = json.dumps(manifest,separators=(",",":")).encode()
(out/"manifest.json").write_bytes(buf)
print("exhausted",len(manifest),"incidence CNFs, verified RUP additions",sum(r[6] for r in manifest),
      "manifest SHA256",sha256(buf).hexdigest(),flush=True)

# Give all five under ONE quotient labeling: cycle 0..7 plus four antipodal edges.
H = nx.cycle_graph(8)
H.add_edges_from((i,i+4) for i in range(4))
for j,G in enumerate(knownG,1):
    weights = min(tuple(G.nodes[p[i]]["weight"] for i in range(8))
                  for p in nx.algorithms.isomorphism.GraphMatcher(H,G).isomorphisms_iter())
    print("Wagner graph",j,"canonical cyclic weights",weights)
```
