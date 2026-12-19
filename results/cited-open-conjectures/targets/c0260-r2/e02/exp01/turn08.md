```python
# Produce a label-independent census comparison key and a short, reproducible
# nonidentity re-pairing certificate using the 584-matching graph in the log.
from collections import Counter, defaultdict
from itertools import combinations, permutations
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import base64, zlib
import networkx as nx
from pysat.solvers import Glucose4

blob = """eNrVl8tuwjAQRff9qWvLqhyVhRtVEe3KSF1QiQX0/zcdZ/xKYsARSVCRIoLjx/GN585wOsr2sgd2OIA+DeQZHTQg6Rd9KdcWfqCl65WuN/iPoMtQn76Hb3IdaQ7XePZdXK/sIWx2b+JEboTpH+HMjfuXk+fTPGbIt5vwyTGfa1XQQCWfusfHcw35vqC169KwCi094Lnd2sbPCa9fN9bPKk9fw8dC3+IT9fo1E/2U188EmPhe+8WO2T2vFjfT8W4R9XOqp12ZfEQQJ+lHy1jSjwbIXqWknw0r8h3vswlzdCrjk3E9XeYLu3J8hnvpe3w/3yR05xqEA7BCMwT1pEZ60X5BLzBGfCbjE+DTGDUd8ok03go/xCJ/uyW+w0fP9+v4BG8tP3+vGOinx3yROtdPYDn94vkb+4tyjQb/3F9Q7S86+ovMO9b4yyZ8U/9rrvGZ0Mh8h7L/mSr/s+waq/rfVz/9mE9U8alt+B7IH/V8lvlun7/l8ofJ3XjN/PFAfsOj+c2M+EyGOchv3yjmt6jOk/JbKf+6jUU+8Vy+5nb+/azNv7vAtXD+7euD9kZ9YCvrA70O3/us+sBsXh8M6hcd+PQVPm9eG9cv5fxR58/9fyiTnEwJrJA/CvXzBUhH7mr8RgmeG7/BwO39+tkuGx/z/CWb7xqfXK2+xyh+6dxJOb++T6X04vGb811yL0vxOz1/wSHXiV+7cX0v3GwK08BmsBaorU9RX5/auvqe6z+JOfVfig/Ux0cxfnX4w/f8+C37SzhNs/hUgU/G+u8PKUQURA=="""
sources = [nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b64decode(blob)).splitlines()]

def edge(u,v):
    return min(u,v), max(u,v)

def profile(g):
    es = sorted(edge(u,v) for u,v in g.edges())
    index = {e:i for i,e in enumerate(es)}
    mask = [sum(1<<u for u in g[v]) for v in range(len(g))]
    occ = [0]*len(es)
    path = []
    def visit(rem):
        if not rem:
            for i in path: occ[i] += 1
            return 1
        verts = rem; best = 4
        while verts:
            b=verts&-verts; verts-=b
            v=b.bit_length()-1; q=mask[v]&rem; d=q.bit_count()
            if d==0: return 0
            if d<best:
                v0,opts,best=v,q,d
                if d==1: break
        total=0
        while opts:
            b=opts&-opts; opts-=b; u=b.bit_length()-1
            path.append(index[edge(v0,u)])
            total+=visit(rem^(1<<v0)^b)
            path.pop()
        return total
    pm=visit((1<<len(g))-1)
    assert sum(occ)==pm*len(g)//2
    return (pm,*sorted(occ))

profiles=[profile(g) for g in sources]
print("Distinct perfect-matching incidence profiles:",len(set(profiles)),"of",len(sources))
print("Perfect-matching totals and multiplicities:",sorted(Counter(p[0] for p in profiles).items()))
def digest(rows):
    data="".join(",".join(map(str,row))+"\n" for row in sorted(rows))
    return sha256(data.encode("ascii")).hexdigest()
print("Sorted (total PMs, sorted edge PM counts) rows SHA256:",digest(profiles))
assert profiles[0][0]==584

def cutsets(g):
    es=sorted(edge(u,v) for u,v in g.edges()); ix={e:i for i,e in enumerate(es)}
    tree=nx.bfs_tree(g,0).to_undirected(); sig=[0]*len(es)
    for k,(u,v) in enumerate(e for e in es if not tree.has_edge(*e)):
        p=nx.shortest_path(tree,u,v)
        for e in [(u,v)]+[edge(x,y) for x,y in zip(p,p[1:])]:
            sig[ix[e]] |= 1<<k
    bucket=defaultdict(list)
    for i,j in combinations(range(len(es)),2):
        bucket[sig[i]^sig[j]].append((i,j))
    out=[]
    for pairs in bucket.values():
        for (i,j),(k,l) in combinations(pairs,2):
            if k<=j: continue
            cut=tuple(es[z] for z in (i,j,k,l))
            h=g.copy(); h.remove_edges_from(cut)
            parts=sorted(nx.connected_components(h),key=lambda s:(len(s),sorted(s)))
            if len(parts)==2 and all(h.subgraph(vs).number_of_edges()>=len(vs) for vs in parts):
                out.append((cut,parts[0],parts[1]))
    return sorted(out,key=lambda item:item[0])

g=sources[0]; source_set=set(profiles)
def target():
    for cut,a,b in cutsets(g):
        p,q=zip(*((u,v) if u in a else (v,u) for u,v in cut))
        assert set(p)<=a and set(q)<=b and len(set(p))==len(set(q))==4
        for perm in permutations(range(4)):
            if sum(i!=v for i,v in enumerate(perm))!=2: continue
            new=set(edge(p[i],q[perm[i]]) for i in range(4))
            removed=set(cut)-new; added=new-set(cut)
            h=g.copy(); h.remove_edges_from(removed); h.add_edges_from(added)
            assert all(d==3 for _,d in h.degree()) and nx.is_connected(h)
            hp=profile(h)
            if hp not in source_set: return h,cut,sorted(removed),sorted(added),hp
h,cut,removed,added,hp=target()
print("Non-census recombination of log's 584 seed: cut",cut,
      "delete",removed,"add",added,"perfect matchings",hp[0])

es=sorted(edge(u,v) for u,v in h.edges())
line=nx.relabel_nodes(nx.line_graph(h),lambda e:edge(*e))
dist=dict(nx.all_pairs_shortest_path_length(line))
def var(i,c): return 6*i+c+1
F=[]
for i in range(len(es)):
    F.append([var(i,c) for c in range(6)])
    F.extend([-var(i,c),-var(i,d)] for c,d in combinations(range(6),2))
for i,j in combinations(range(len(es)),2):
    d=dist[es[i]][es[j]]
    F.extend([-var(i,c),-var(j,c)] for c,s in enumerate((1,1,2,2,2,2)) if d<=s)
with Glucose4(bootstrap_with=F,with_proof=True) as sol:
    if not sol.solve():
        out=Path(mkdtemp(prefix="fourcut-proof-"))
        (out/"g.edges").write_text(repr(es))
        (out/"g.cnf").write_text(f"p cnf {6*len(es)} {len(F)}\n"+
            "".join(" ".join(map(str,c))+" 0\n" for c in F))
        (out/"g.drat").write_text("\n".join(sol.get_proof())+"\n")
        raise RuntimeError(f"Unverified UNSAT; edges={es}; artifacts={out}")
    m=set(sol.get_model())
digits=[]
for i in range(len(es)):
    c,=[c for c in range(6) if var(i,c) in m]
    digits.append(c)
mins=[]
for c in range(6):
    group=[e for e,d in zip(es,digits) if c==d]
    mins.append(min((dist[e][f] for e,f in combinations(group,2)),default=float("inf")))
assert all(d>=s+1 for d,s in zip(mins,(1,1,2,2,2,2)))
print("CNF variables, clauses:",6*len(es),len(F))
print("SAT digits:","".join(map(str,digits)))
print("Color class sizes:",[digits.count(c) for c in range(6)],"minimum line distances:",mins)
```
