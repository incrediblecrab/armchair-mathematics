```python
from itertools import combinations as cb, permutations
from functools import lru_cache
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
import gzip, json, time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool

start = time.monotonic()
dest = Path(mkdtemp(prefix="ap6-210-tight-", dir="."))
print("certificate directory", dest, flush=True)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def floor_red(n):
    return (n-4)*(n-5)//2 if n >= 6 else 0

def mask(g):
    return sum(1 << k for k,(i,j) in enumerate(cb(range(len(g)),2)) if g[i] >> j & 1)

def adj(n,m):
    g = [0]*n
    for k,(i,j) in enumerate(cb(range(n),2)):
        if m >> k & 1:
            g[i] |= 1 << j
            g[j] |= 1 << i
    return tuple(g)

@lru_cache(None)
def comps(t,n):
    if n == 1: return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in comps(t-i,n-1))

atlas = []
for G in nx.graph_atlas_g():
    if len(G) != 6: continue
    G = nx.convert_node_labels_to_integers(G)
    g = tuple(sum(1 << j for j in G[i]) for i in range(6))
    aut = tuple(tuple(p[i] for i in range(6)) for p in
                nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    sub = []
    for t in range(1,64):
        u = tuple(bits(t)); k = len(u)
        h = sum((g[i]&t).bit_count() for i in u)//2
        c = sum(r&t == t for r in g)
        sub.append((t,u,k,h,c))
    atlas.append((g,aut,sub))

def outer(a):
    for H,aut,sub in atlas:
        h = sum(map(int.bit_count,H))//2
        extra = 126+a-h-210
        if extra < 0 or any(b<floor_red(k+1) or (k>=5 and 2*b==k*(k-1))
                            for t,u,k,b,c in sub): continue
        for z in comps(extra,6):
            w = tuple(x+r.bit_count() for x,r in zip(z,H))
            for t,u,k,b,c in sub:
                s = sum(w[i] for i in u)
                if 2*b==k*(k-1) and s<18+c-(0,18,12,5,0)[k]: break
                if a+18*k+b-s<max(floor_red(18+k),floor_red(19+k)-18): break
            else:
                if not any(tuple(w[j] for j in p)<w for p in aut):
                    yield H,w

def rooted(a):
    # T is the common red 12-side in A of one tight outer red pair;
    # J=A\T. No maximum-red or minimum-red saturation assumption.
    for J,aut,sub in atlas:
        h = sum(map(int.bit_count,J))//2
        if any(b<floor_red(k) or (k>=4 and 2*b==k*(k-1)) for t,u,k,b,c in sub): continue
        for base in (28,29):
            extra = base+72-h-a
            if extra<0: continue
            for z in comps(extra,6):
                q = tuple(x+r.bit_count() for x,r in zip(z,J))
                if any(tuple(q[j] for j in p)<q for p in aut): continue
                for t,u,k,b,c in sub:
                    s = sum(q[i] for i in u)
                    if base+12*k+b-s<floor_red(12+k): break
                    if 2*b==k*(k-1) and s<12+c-(0,12,5,0)[k]: break
                else:
                    alt={0}
                    for t,u,k,b,c in sub:
                        if any(12-k-q[i]+(J[i]&t).bit_count()>5 for i in u): continue
                        if any((J[i]&J[j]&t) or q[i]+q[j]<12-k
                               for i,j in cb(u,2) if J[i]>>j&1): continue
                        alt.add(t)
                    stabilizer = tuple(p for p in aut if all(q[p[i]]==q[i] for i in range(6)))
                    yield base,J,q,frozenset(alt),stabilizer

def projections(H,w,alt,stab):
    red = [(i,j) for i,j in cb(range(6),2) if H[i]>>j&1]
    tight = [p for p in red if sum(w[i] for i in p)==6]
    assert tight
    root = min(tight, key=lambda p:(-sum(any(v in s for v in p) for s in tight),p))
    fixed = set(root) if len(alt)>1 else set(i for p in tight for i in p)
    dom = [[m for m in range(64) if m.bit_count()<=w[i]
            and (i not in fixed or m.bit_count()==w[i])] for i in range(6)]
    order = list(root)
    while len(order)<6:
        order.append(min((i for i in range(6) if i not in order),
                         key=lambda i:(-sum(tuple(sorted((i,j))) in tight for j in order),
                                       len(dom[i]),i)))
    im = tuple(tuple(sum(1<<p[j] for j in bits(m)) for m in range(64)) for p in stab)
    Z=[0]*6
    def go(s,autos):
        if s==6:
            yield tuple(Z)
            return
        i=order[s]
        for m in dom[i]:
            if any(p[m]<m for p in autos): continue
            if s==1 and m^Z[order[0]]!=63: continue
            ti=w[i]-m.bit_count()
            for j in order[:s]:
                if not H[i]>>j&1: continue
                tj=w[j]-Z[j].bit_count()
                union=m|Z[j]
                bound=union.bit_count()+ti+tj
                if bound<6 or (bound==6 and (63^union) not in alt): break
            else:
                Z[i]=m
                yield from go(s+1,tuple(p for p in autos if p[m]==m))
    yield from go(0,im)

def outside(J,H,Z):
    X=list(J)+[r<<6 for r in H]+[63]
    for j in range(6): X[j]|=1<<12
    for i,z in enumerate(Z):
        X[6+i]|=63^z
        for j in bits(63^z): X[j]|=1<<(6+i)
    return tuple(X)

full=(1<<13)-1
ff=[floor_red(i) for i in range(26)]
idx=[(s&-s).bit_length()-1 for s in range(8192)]
sz=[s.bit_count() for s in range(8192)]

def filter_x(base,X,q):
    deg=[12-q[i]+r.bit_count() for i,r in enumerate(X)]
    if max(deg)>18: return "degree"
    if sum(map(int.bit_count,X))<72: return "13-cut"
    # Every 18-pivot, not only the designated one, has 92..94 edges
    # in its red neighbourhood: 95 was eliminated in turn 9. For a
    # pivot red-complete to T this count is known without the T labels.
    for i in range(13):
        if deg[i]!=18 or q[i]: continue
        row=X[i]
        ai=base+sum(12-q[j] for j in bits(row))+sum((X[j]&row).bit_count() for j in bits(row))//2
        if not 92<=ai<=94: return "secondary pivot"
    def clique(t,r,z,c):
        while t:
            b=t&-t; t^=b; i=b.bit_length()-1
            k=r+1; s=z+q[i]; cc=c&X[i]
            if k>=5 or max(0,12-s)+cc.bit_count()>(0,18,12,5,0)[k]: return False
            if not clique(t&X[i],k,s,cc): return False
        return True
    if not clique(full,0,0,full): return "red clique"
    er=[0]*8192; qs=[0]*8192
    for s in range(1,8192):
        u=s&(s-1); i=idx[s]; k=sz[s]
        h=er[s]=er[u]+(X[i]&u).bit_count()
        z=qs[s]=qs[u]+q[i]
        if h<ff[k] or base+12*k+h-z<ff[12+k]: return "hereditary cut"
    assert er[-1]+base+156-qs[-1]==210
    return "pass"

# Cheap exact-invariant buckets; only an actual weighted isomorphism
# may discard a representative. Retain origins for subsequent full SAT.
buckets=defaultdict(list); reps=[]; origins=defaultdict(set)
def register(base,X,q,origin):
    G=nx.Graph()
    G.add_nodes_from((i,{"q":v}) for i,v in enumerate(q))
    G.add_edges_from((i,j) for i,j in cb(range(13),2) if X[i]>>j&1)
    sig=(base,tuple(sorted((q[i],X[i].bit_count(),tuple(sorted(q[j] for j in bits(X[i]))))
                           for i in range(13))))
    for k,R in buckets[sig]:
        if nx.is_isomorphic(G,R,node_match=lambda a,b:a["q"]==b["q"]):
            origins[k].add(origin)
            return
    k=len(reps); reps.append((base,X,q)); buckets[sig].append((k,G)); origins[k].add(origin)

for a in (92,93,94):
    inn=list(rooted(a)); out=list(outer(a))
    print("a",a,"outer",len(out),"rooted 12+6",len(inn),
          "(T edges,number of nonempty alternative J sets)",
          sorted(Counter((b,len(alt)-1) for b,J,q,alt,stab in inn).items()),flush=True)
    if a==94: continue
    stats=Counter()
    for H,w in out:
        for base,J,jq,alt,stab in inn:
            for Z in projections(H,w,alt,stab):
                X=outside(J,H,Z)
                q=jq+tuple(w[i]-Z[i].bit_count() for i in range(6))+(0,)
                code=filter_x(base,X,q); stats[code]+=1
                if code=="pass": register(base,X,q,(a,mask(H),w))
    print("a",a,"projection results",dict(stats),"cumulative weighted X classes",len(reps),
          "elapsed",round(time.monotonic()-start,1),flush=True)

# Test AP6 orderability of each fixed X using precisely the two strict
# middle-edge threshold witnesses. Ordered 13-vertex models here are
# partial objects, never 25-vertex certificates.
def ordertest(X):
    n=len(X); V=range(n); P=IDPool(); C=[]
    lt=[[0]*n for _ in V]
    for i,j in cb(V,2):
        lt[i][j]=P.id(); lt[j][i]=-lt[i][j]
    for i,j,k in cb(V,3):
        C.extend([[-lt[i][j],-lt[j][k],lt[i][k]],[lt[i][j],lt[j][k],-lt[i][k]]])
    for i,j in cb(V,2):
        if not (X[i]^X[j])&~((1<<i)|(1<<j)): C.append([lt[i][j]])
    N=[tuple(bits(full^r^(1<<i))) for i,r in enumerate(X)]
    L={}; S={}
    for i in V:
        for j in N[i]:
            L[i,j]=P.id(); S[i,j]=P.id()
            for v in N[i]:
                if v!=j: C.extend([[-lt[v][j],L[i,j]],[-lt[i][v],-lt[v][j],S[i,j]]])
    for b in V:
        for e in N[b]:
            fvar=P.id()
            for f in N[b]:
                if e!=f: C.append([-lt[e][f],-L[f,b],fvar])
            for c in N[e]:
                if b!=c: C.append([-lt[b][e],-fvar,-lt[b][c],-S[c,e]])
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        if s.solve():
            m=set(s.get_model())
            o=sorted(V,key=lambda i:sum(lt[j][i] in m for j in V if j!=i))
            assert not any(all(not X[o[i]]>>o[j]&1 for i,j in
                               ((a,f),(b,f),(b,e),(c,e),(c,d))) for a,b,c,d,e,f in cb(V,6))
            return True,o
        proof=s.get_proof() or []
    if not proof or proof[-1].strip()!="0": proof=list(proof)+["0"]
    with Solver(name="g3",bootstrap_with=C) as v:
        adds=0
        for line in proof:
            if line.startswith("d "): continue
            c=list(map(int,line.split())); assert c.pop()==0
            ok,_=v.propagate(assumptions=[-z for z in c]); assert not ok
            v.add_clause(c); adds+=1
    label="X"+hex(mask(X))[2:]
    cnf="p cnf %d %d\n"%(P.top,len(C))+"".join(" ".join(map(str,c))+" 0\n" for c in C)
    for ext,raw in (("cnf",cnf),("drup","\n".join(proof)+"\n")):
        (dest/(label+"."+ext+".gz")).write_bytes(gzip.compress(raw.encode(),compresslevel=1,mtime=0))
    return False,adds

cache={}; live=[]; orderstats=Counter()
for k,(base,X,q) in enumerate(reps):
    if time.monotonic()-start>265:
        print("order search stopped before class",k,"of",len(reps),flush=True)
        break
    m=mask(X)
    if m not in cache: cache[m]=ordertest(X)
    ok,detail=cache[m]; orderstats[ok]+=1
    if ok: live.append((base,hex(m),q,sorted(origins[k])))
rows=[(b,hex(mask(g)),q,sorted(origins[k])) for k,(b,g,q) in enumerate(reps)]
raw=json.dumps(rows,separators=(",",":")).encode()
(dest/"weighted-X.json.gz").write_bytes(gzip.compress(raw,mtime=0))
print("weighted X census",len(rows),"digest",sha256(raw).hexdigest(),
      "X-order results",dict(orderstats),
      "checked distinct-mask proof additions",sum(v for ok,v in cache.values() if not ok),flush=True)
print("survivor counts by (a,T edges)",
      sorted(Counter((a,b) for b,m,q,orig in live for a in set(x[0] for x in orig)).items()),
      "surviving weighted X data",live if len(live)<=40 else live[:12],flush=True)
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
