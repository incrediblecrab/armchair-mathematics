```python
from collections import Counter, defaultdict
from itertools import combinations, permutations
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import base64, zlib
import networkx as nx
import numpy as np
from pysat.solvers import Glucose4

blob = """eNrVl8tuwjAQRff9qWvLqhyVhRtVEe3KSF1QiQX0/zcdZ/xKYsARSVCRIoLjx/GN585wOsr2sgd2OIA+DeQZHTQg6Rd9KdcWfqCl65WuN/iPoMtQn76Hb3IdaQ7XePZdXK/sIWx2b+JEboTpH+HMjfuXk+fTPGbIt5vwyTGfa1XQQCWfusfHcw35vqC169KwCi094Lnd2sbPCa9fN9bPKk9fw8dC3+IT9fo1E/2U188EmPhe+8WO2T2vFjfT8W4R9XOqp12ZfEQQJ+lHy1jSjwbIXqWknw0r8h3vswlzdCrjk3E9XeYLu3J8hnvpe3w/3yR05xqEA7BCMwT1pEZ60X5BLzBGfCbjE+DTGDUd8ok03go/xCJ/uyW+w0fP9+v4BG8tP3+vGOinx3yROtdPYDn94vkb+4tyjQb/3F9Q7S86+ovMO9b4yyZ8U/9rrvGZ0Mh8h7L/mSr/s+waq/rfVz/9mE9U8alt+B7IH/V8lvlun7/l8ofJ3XjN/PFAfsOj+c2M+EyGOchv3yjmt6jOk/JbKf+6jUU+8Vy+5nb+/azNv7vAtXD+7euD9kZ9YCvrA70O3/us+sBsXh8M6hcd+PQVPm9eG9cv5fxR58/9fyiTnEwJrJA/CvXzBUhH7mr8RgmeG7/BwO39+tkuGx/z/CWb7xqfXK2+xyh+6dxJOb++T6X04vGb811yL0vxOz1/wSHXiV+7cX0v3GwK08BmsBaorU9RX5/auvqe6z+JOfVfig/Ux0cxfnX4w/f8+C37SzhNs/hUgU/G+u8PKUQURA=="""
source_data = zlib.decompress(base64.b64decode(blob))
sources = [nx.from_graph6_bytes(s) for s in source_data.splitlines()]
print("Reconstructed source count and SHA256:", len(sources), sha256(source_data).hexdigest(), flush=True)

def edge(u,v):
    return (u,v) if u<v else (v,u)

def es(g):
    return sorted(edge(u,v) for u,v in g.edges())

def g6(g):
    return nx.to_graph6_bytes(g, nodes=range(len(g)), header=False).strip().decode()

def invariant(g):
    a=nx.to_numpy_array(g,nodelist=range(len(g)),dtype=np.int64)
    w=a; cols=[]
    for _ in range(9):
        z=w@a
        cols.extend(((w*w).sum(1),(w*z).sum(1)))
        w=z
    rows=[row.tobytes() for row in np.column_stack(cols)]
    nx.set_node_attributes(g,dict(enumerate(rows)),"sig")
    return sha256(b"".join(sorted(rows))).digest()

def isomap(h,g):
    if hasattr(nx,"vf2pp_isomorphism"):
        return nx.vf2pp_isomorphism(h,g,node_label="sig")
    gm=nx.algorithms.isomorphism.GraphMatcher(h,g,node_match=lambda a,b:a["sig"]==b["sig"])
    return next(gm.isomorphisms_iter(),None)

class Registry:
    def __init__(self):
        self.items=[]; self.buckets=defaultdict(list)
    def insert(self,g):
        bucket=self.buckets[invariant(g)]
        for idx in bucket:
            m=isomap(self.items[idx],g)
            if m is not None: return idx,m
        idx=len(self.items); self.items.append(g); bucket.append(idx)
        return idx,None

def cuts(g):
    ee=es(g); ix={e:i for i,e in enumerate(ee)}
    t=nx.bfs_tree(g,0).to_undirected()
    s=[0]*len(ee)
    for k,(u,v) in enumerate(e for e in ee if not t.has_edge(*e)):
        p=nx.shortest_path(t,u,v)
        for e in [(u,v)]+[edge(x,y) for x,y in zip(p,p[1:])]:
            s[ix[e]] |= 1<<k
    if 0 in s or len(set(s))!=len(s): return None
    one={x:i for i,x in enumerate(s)}; two=defaultdict(list)
    for i,j in combinations(range(len(ee)),2):
        x=s[i]^s[j]; two[x].append((i,j))
        k=one.get(x,-1)
        if k>j and not(set(ee[i])&set(ee[j])&set(ee[k])): return None
    result=[]
    for pairs in two.values():
        for (i,j),(k,l) in combinations(pairs,2):
            if j>=k: continue
            h=g.copy(); deleted=[ee[z] for z in (i,j,k,l)]
            h.remove_edges_from(deleted)
            parts=list(nx.connected_components(h))
            if len(parts)==2 and all(h.subgraph(vs).number_of_edges()>=len(vs) for vs in parts):
                assert all((u in parts[0])!=(v in parts[0]) for u,v in deleted)
                result.append(parts)
    return result

def odd_four(g):
    n=len(g); full=(1<<n)-1; mate=[-1]*n
    ns=[list(g[v]) for v in range(n)]
    masks=[sum(1<<u for u in row) for row in ns]; hist=Counter()
    def visit(r):
        if not r:
            todo=full; odd=0
            while todo:
                v=(todo&-todo).bit_length()-1; prev=-1; size=0
                while todo>>v&1:
                    todo^=1<<v; size+=1
                    prev,v=v,next(u for u in ns[v] if u!=prev and u!=mate[v])
                odd+=size%2
            if odd<4: return False
            hist[odd]+=1; return True
        t=r; best=4
        while t:
            b=t&-t; t-=b; v=b.bit_length()-1; o=masks[v]&r; k=o.bit_count()
            if k==0: return True
            if k<best:
                v0,q,best=v,o,k
                if k==1: break
        while q:
            b=q&-q; q-=b; u=b.bit_length()-1
            mate[u]=v0; mate[v0]=u
            if not visit(r^b^(1<<v0)): return False
        return True
    return dict(sorted(hist.items())) if visit(full) and hist[4] else None

def fragment(g,vs):
    ids={v:i for i,v in enumerate(sorted(vs))}
    h=nx.empty_graph(len(ids))
    h.add_edges_from((ids[u],ids[v]) for u,v in g.subgraph(vs).edges())
    return h

def acts(h):
    p=tuple(sorted(v for v,d in h.degree() if d==2))
    assert len(p)==4 and all(d in (2,3) for _,d in h.degree())
    gm=nx.algorithms.isomorphism.GraphMatcher(h,h,node_match=lambda a,b:a["sig"]==b["sig"])
    action={}
    for m in gm.isomorphisms_iter():
        q=tuple(p.index(m[v]) for v in p)
        action.setdefault(q,tuple(m[v] for v in range(len(h))))
    return p,action

def check(ee,col):
    assert set(ee)==col.keys()
    used=[set() for _ in range(6)]; counts=Counter()
    for (u,v),c in col.items():
        assert 0<=c<6 and u!=v and u not in used[c] and v not in used[c]
        used[c].update((u,v)); counts[c]+=1
    for c in range(2,6):
        assert sum(u in used[c] and v in used[c] for u,v in ee)==counts[c]

def packing(g):
    ee=es(g); ix={e:i for i,e in enumerate(ee)}
    line=nx.relabel_nodes(nx.line_graph(g),lambda e:edge(*e))
    F=[]
    for i,e in enumerate(ee):
        v=6*i+1
        F.append(list(range(v,v+6)))
        F.extend([-v-c,-v-d] for c,d in combinations(range(6),2))
        for f,d in sorted(nx.single_source_shortest_path_length(line,e,cutoff=2).items()):
            j=ix[f]
            if j>i:
                F.extend([-v-c,-6*j-1-c] for c in range(0 if d==1 else 2,6))
    with Glucose4(bootstrap_with=F,with_proof=True) as sol:
        if not sol.solve():
            out=Path(mkdtemp(prefix="fourcut-candidate-"))
            (out/"g.edges").write_text(repr(ee))
            (out/"g.cnf").write_text(f"p cnf {6*len(ee)} {len(F)}\n"+
                "".join(" ".join(map(str,c))+" 0\n" for c in F))
            (out/"g.drat").write_text("\n".join(sol.get_proof())+"\n")
            raise RuntimeError(f"Unverified UNSAT: {g6(g)}; {ee}; proof {out}")
        m=set(sol.get_model())
    result={}
    for i,e in enumerate(ee):
        c,=[c for c in range(6) if 6*i+c+1 in m]
        result[e]=c
    check(ee,result)
    return result

def transport(col,m):
    return {edge(m[u],m[v]):c for (u,v),c in col.items()}

def girth(g):
    h=g.copy(); best=len(g)+1
    for u,v in es(g):
        h.remove_edge(u,v)
        best=min(best,1+nx.shortest_path_length(h,u,v))
        h.add_edge(u,v)
    return best

src=Registry(); frags=Registry(); pool=Registry()
data=[]; cutnums=[]; girths=Counter(); hists=[]
for g in sources:
    assert len(g)==44 and nx.is_connected(g) and set(dict(g.degree()).values())=={3}
    assert src.insert(g)[1] is None
    hist=odd_four(g); cs=cuts(g)
    assert hist and cs
    hists.append(hist); cutnums.append(len(cs)); girths[girth(g)]+=1
    for parts in cs:
        for vs in parts:
            h=fragment(g,vs); idx,m=frags.insert(h)
            if m is None: data.append(acts(h))
print("Source girths:",sorted(girths.items()),"cyclic four-cut counts:",cutnums,"sum",sum(cutnums))
print("2-factor odd cycles across all sources:",sorted(sum((Counter(h) for h in hists),Counter()).items()))
print("Fragment types by order:",sorted(Counter(map(len,frags.items)).items()),flush=True)

allperm=set(permutations(range(4)))
raw=Counter(); distinct=Counter(); orbitcount=Counter(); pairs=Counter()
known_certs=[]; src_seen=set(); extra=[]; certdigest=sha256(); example=None
for i,a in enumerate(frags.items):
    na=len(a); p,aa=data[i]
    for j in range(i,len(frags.items)):
        b=frags.items[j]; n=na+len(b)
        if n>44: continue
        q,bb=data[j]; pairs[n]+=1
        fixed=set(es(a))|{(u+na,v+na) for u,v in es(b)}
        def glued(perm):
            return fixed|{(u,na+q[perm[k]]) for k,u in enumerate(p)}
        remaining=allperm.copy()
        while remaining:
            perm=min(remaining); orbitcount[n]+=1
            ge=glued(perm); g=nx.empty_graph(n); g.add_edges_from(sorted(ge))
            assert len(ge)==3*n//2 and set(dict(g.degree()).values())=={3} and nx.is_connected(g)
            idx,m=pool.insert(g)
            if m is None:
                col=packing(g); known_certs.append(col); distinct[n]+=1
                digits="".join(str(col[e]) for e in sorted(ge))
                text=g6(g); certdigest.update((text+" "+digits+"\n").encode())
                if n==44:
                    hist=odd_four(g)
                    if hist and cuts(g) is not None:
                        sid,sm=src.insert(g)
                        if sm is None:
                            extra.append(text)
                            print("NEW QUALIFIED SOURCE",sid,hist,text,digits,flush=True)
                        src_seen.add(sid)
                    elif example is None:
                        example=(i,j,perm,text,digits)
            else:
                col=transport(known_certs[idx],m)
            # Map an orbit representative's actual edge colors to each
            # labeled permutation. Check that target's exact edge set too.
            orbit={}
            for alpha,ma in aa.items():
                for beta,mb in bb.items():
                    target=tuple(beta[perm[alpha.index(k)]] for k in range(4))
                    vert=ma+tuple(na+x for x in mb)
                    orbit.setdefault(target,vert)
                    if i==j:
                        swapped=tuple(x+na if x<na else x-na for x in vert)
                        orbit.setdefault(tuple(target.index(k) for k in range(4)),swapped)
            assert perm in orbit and orbit.keys()<=remaining
            for target,vert in orbit.items():
                check(glued(target),transport(col,vert))
                raw[n]+=1
            remaining-=orbit.keys()
assert all(raw[n]==24*pairs[n] for n in pairs)
assert set(range(len(sources)))<=src_seen
print("Order: eligible pairs, verified labeled gluings, boundary-orbit reps, distinct verified SAT")
for n in sorted(raw): print(n,pairs[n],raw[n],orbitcount[n],distinct[n])
print("Totals:",sum(pairs.values()),sum(raw.values()),sum(orbitcount.values()),sum(distinct.values()))
print("Recovered source classes in the output:",len(src_seen),"additional qualified classes:",len(extra))
print("Distinct graph6/color transcript SHA256:",certdigest.hexdigest())
print("Example recombination (i,j,permutation,graph6,colors):",example)
```
