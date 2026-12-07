```python
from itertools import combinations as cb, combinations_with_replacement as cwr
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
import gzip, json, time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool

start=time.monotonic()
dest=Path(mkdtemp(prefix="ap6-94-core-census-",dir="."))
print("artifacts",dest,flush=True)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def adj(n,m):
    g=[0]*n
    for k,(i,j) in enumerate(cb(range(n),2)):
        if m>>k&1:
            g[i]|=1<<j
            g[j]|=1<<i
    return tuple(g)

def mask(g):
    return sum(1<<k for k,(i,j) in enumerate(cb(range(len(g)),2)) if g[i]>>j&1)

def floorred(n):
    return (n-4)*(n-5)//2 if n>=6 else 0

def nxg(g):
    G=nx.Graph(); G.add_nodes_from(range(len(g)))
    G.add_edges_from((i,j) for i,j in cb(range(len(g)),2) if g[i]>>j&1)
    return G

def join(G,H,W):
    d,m=len(G),len(H); A=(1<<d)-1
    t=list(G)+[v<<d for v in H]+[A]
    for i in range(d): t[i]|=1<<(d+m)
    for j,w in enumerate(W):
        t[d+j]|=A^w
        for i in bits(A^w): t[i]|=1<<(d+j)
    return tuple(t)

def canonical(g):
    # Equitable refinement, followed by individualization. Vertices
    # of a cell of pairwise twins need not be ordered in all ways.
    def go(cells):
        while True:
            rr=[]
            for cell in cells:
                groups=defaultdict(int)
                for i in bits(cell):
                    groups[tuple((g[i]&s).bit_count() for s in cells)]|=1<<i
                rr.extend(groups[k] for k in sorted(groups))
            if len(rr)==len(cells): break
            cells=rr
        for k,s in enumerate(cells):
            if s&(s-1)==0: continue
            u=next(bits(s)); twins=[]
            for i in bits(s):
                if not any((g[i]^g[j])&~((1<<i)|(1<<j))==0 for j in twins):
                    twins.append(i)
            if len(twins)>1:
                return min(go(cells[:k]+[1<<i,s^(1<<i)]+cells[k+1:]) for i in twins)
        o=[i for s in cells for i in bits(s)]
        return sum(1<<k for k,(i,j) in enumerate(cb(o,2)) if g[i]>>j&1)
    return go([(1<<len(g))-1])

@lru_cache(None)
def comps(t,n):
    if n==1: return ((t,),)
    return tuple((i,)+z for i in range(t+1) for z in comps(t-i,n-1))

atlas=defaultdict(list)
for G in nx.graph_atlas_g():
    m=len(G)
    if m not in (5,6): continue
    G=nx.convert_node_labels_to_integers(G)
    H=tuple(sum(1<<j for j in G[i]) for i in range(m))
    aut=[tuple(p[i] for i in range(m)) for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    sub=[]
    for t in range(1,1<<m):
        u=tuple(bits(t)); k=len(u)
        h=sum((H[i]&t).bit_count() for i in u)//2
        sub.append((t,u,k,h,sum((r&t)==t for r in H)))
    atlas[m].append((H,aut,sub))

def profiles(d):
    m=17-d
    for H,aut,sub in atlas[m]:
        if any(h<floorred(k+1) or (k>=4 and 2*h==k*(k-1)) for t,u,k,h,c in sub): continue
        eh=sum(map(int.bit_count,H))//2
        for b in range(floorred(d),1+(26 if d==11 else 29)):
            slack=d*(m+1)+b-eh-94
            if slack<0: continue
            for z in comps(slack,m):
                w=tuple(r.bit_count()+v for r,v in zip(H,z))
                if any(tuple(w[j] for j in p)<w for p in aut): continue
                for t,u,k,h,c in sub:
                    s=sum(w[i] for i in u)
                    if 2*h==k*(k-1) and s<d+c-(0,d,5,0)[k]: break
                    if b+d*k+h-s<max(floorred(d+k),floorred(d+k+1)-d): break
                else: yield b,H,w
prof={d:list(profiles(d)) for d in (11,12)}
print("94-edge profiles by (maximum degree, base edges)",
      sorted(Counter((d,b) for d,ps in prof.items() for b,H,w in ps).items()),flush=True)

# Unordered 11-side census without assuming that it extends to a
# 12-side. Root at a degree-five vertex, whose five neighbours form
# an independent set. Rows in that set are interchangeable.
needed={b for b,H,w in prof[11]}
assert min(needed)>22
base11=defaultdict(set)
raw11=0
for H,aut,sub in atlas[5]:
    if any(k==3 and h==3 or k==5 and h==0 for _,_,k,h,_ in sub): continue
    h=sum(map(int.bit_count,H))//2
    ind=[t for t,u,k,he,c in sub if he==0]
    opts=[0]+[t for t in ind if t.bit_count()<=4]
    for rows in cwr(opts,5):
        b=5+h+sum(t.bit_count() for t in rows)
        if b not in needed: continue
        if any(H[j].bit_count()+sum(t>>j&1 for t in rows)>5 for j in range(5)): continue
        if any(t.bit_count()+sum(not(r&t) for r in rows)>5 for t in ind): continue
        W=tuple(sum(1<<i for i,r in enumerate(rows) if not r>>j&1) for j in range(5))
        raw11+=1; base11[b].add(canonical(join((0,)*5,H,W)))
bases={(11,b):sorted(v) for b,v in base11.items()}
for b,ms in [(28,[690332722468341632,690332756827817856,1266793370056771200,2399619726634821440]),
             (29,[690332756828080000])]:
    bases[12,b]=sorted({canonical(adj(12,m)) for m in ms})
print("11-side raw",raw11,"base census",{k:len(v) for k,v in bases.items()},
      "11-side masks",{b:sorted(v) for b,v in base11.items()},flush=True)

@lru_cache(None)
def side_tables(d,bm):
    G=adj(d,bm); A=(1<<d)-1
    B=tuple(A^r^(1<<i) for i,r in enumerate(G))
    omega=bytearray(1<<d); alpha=bytearray(1<<d); er=bytearray(1<<d)
    for t in range(1,1<<d):
        b=t&-t; i=b.bit_length()-1; u=t^b
        omega[t]=max(omega[u],1+omega[u&G[i]])
        alpha[t]=max(alpha[u],1+alpha[u&B[i]])
        er[t]=er[u]+(u&G[i]).bit_count()
    twins=[(i,j) for i,j in cb(range(d),2) if not (G[i]^G[j])&~((1<<i)|(1<<j))]
    return G,omega,alpha,er,twins

def attachments(d,bm,H,w):
    G,rr,bb,er,twins=side_tables(d,bm)
    m=len(H); A=(1<<d)-1
    domains=[[sum(1<<i for i in u) for u in cb(range(d),v)] for v in w]
    for j in range(m):
        domains[j]=[v for v in domains[j] if bb[v]<5]
    o=[]
    while len(o)<m:
        o.append(min((j for j in range(m) if j not in o),
                     key=lambda j:(not bool(o and any(H[j]>>i&1 for i in o)),
                                   len(domains[j]),-H[j].bit_count(),j)))
    checks=[[] for _ in o]
    for t in range(1,1<<m):
        u=tuple(bits(t)); k=len(u)
        if k<=1: continue
        red=sum((H[i]&t).bit_count() for i in u)//2
        if 2*red==k*(k-1): checks[max(o.index(j) for j in u)].append((True,4-k,u))
        if red==0: checks[max(o.index(j) for j in u)].append((False,6-k,u))
    W=[0]*m
    def go(s,ties):
        if s==m:
            x=join(G,H,W)
            if max(map(int.bit_count,x))<=d: yield x
            return
        j=o[s]
        for v in domains[j]:
            if any((v>>i&1)<(v>>l&1) for i,l in ties): continue
            W[j]=v
            for red,b,u in checks[s]:
                h=A
                for i in u: h &= A^W[i] if red else W[i]
                if (rr if red else bb)[h]>=b: break
            else:
                yield from go(s+1,[(i,l) for i,l in ties if not ((v>>i^v>>l)&1)])
    yield from go(0,twins)

# A further pruning that uses the 210-edge hypothesis directly: a
# degree-12 vertex in the core has a triangle-free 12-neighbourhood
# and thus must realize one of the five catalogued unordered graphs.
seen12={}
canon12=set(bases[12,28]+bases[12,29])
def local12(g):
    for r in g:
        if r.bit_count()!=12: continue
        u=tuple(bits(r))
        m=sum(1<<k for k,(i,j) in enumerate(cb(u,2)) if g[i]>>j&1)
        if m not in seen12:
            seen12[m]=m.bit_count() in (28,29) and canonical(adj(12,m)) in canon12
        if not seen12[m]: return False
    return True

# First find which fixed 94-edge cores genuinely admit an AP6-free
# order. Order rejection is hereditary; cache small induced obstructions
# common to many cores instead of reproving every rejection separately.
def ordercnf(g):
    n=len(g); V=range(n); P=IDPool(); lt=[[0]*n for _ in V]; C=[]
    for i,j in cb(V,2):
        lt[i][j]=P.id(); lt[j][i]=-lt[i][j]
    for i,j,k in cb(V,3):
        C.extend([[-lt[i][j],-lt[j][k],lt[i][k]],[lt[i][j],lt[j][k],-lt[i][k]]])
    for i,j in cb(V,2):
        if not (g[i]^g[j])&~((1<<i)|(1<<j)): C.append([lt[i][j]])
    N=[tuple(bits(((1<<n)-1)^r^(1<<i))) for i,r in enumerate(g)]
    L={}; S={}
    for i in V:
        for j in N[i]:
            L[i,j]=P.id(); S[i,j]=P.id()
            for z in N[i]:
                if z!=j:
                    C.append([-lt[z][j],L[i,j]])
                    C.append([-lt[i][z],-lt[z][j],S[i,j]])
    for b in V:
        for e in N[b]:
            F=P.id()
            for f in N[b]:
                if f!=e: C.append([-lt[e][f],-L[f,b],F])
            for c in N[e]:
                if c!=b: C.append([-lt[b][e],-F,-lt[b][c],-S[c,e]])
    return C,lt,P.top

def ordertest(n,m):
    g=adj(n,m); C,lt,nv=ordercnf(g)
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        if s.solve():
            sol=set(s.get_model())
            o=sorted(range(n),key=lambda i:sum(lt[j][i] in sol for j in range(n) if i!=j))
            p=sum(1<<k for k,(i,j) in enumerate(cb(o,2)) if g[i]>>j&1)
            h=adj(n,p)
            k4=sum(all(h[i]>>j&1 for i,j in cb(u,2)) for u in cb(range(n),4))
            ap=sum(not any(h[i]>>j&1 for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                   for a,b,c,d,e,f in cb(range(n),6))
            assert k4==ap==0
            return p,0
        proof=list(s.get_proof() or [])
    if not proof or proof[-1].strip()!="0": proof.append("0")
    adds=0
    with Solver(name="g3",bootstrap_with=C) as v:
        for line in proof:
            if line.startswith("d "): continue
            c=list(map(int,line.split())); assert c.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in c]); assert not ok
            v.add_clause(c); adds+=1
    # The supplied deterministic ordercnf and the graph mask reconstruct
    # every original clause; store both the graph and replayable proof.
    (dest/("%d_%x.drup.gz"%(n,m))).write_bytes(gzip.compress(("\n".join(proof)+"\n").encode(),compresslevel=1,mtime=0))
    return None,adds

for b in sorted(needed):
    vals=bases[11,b]
    keep=[]; adds=0
    for bm in vals:
        v,count=ordertest(11,bm); adds+=count
        if v is not None: keep.append(bm)
    bases[11,b]=keep
    print("orderable 11-bases",b,len(keep),"of",len(vals),"checked additions",adds,flush=True)

cores=set(); dep=defaultdict(set); exhausted=True
for d in (12,11):
    counts=Counter()
    jobs=sorted((b,mask(H),w,bm) for b,H,w in prof[d] for bm in bases[d,b])
    for ix,(b,hm,w,bm) in enumerate(jobs):
        if time.monotonic()-start>165:
            print("generation stopped before job",d,ix,"of",len(jobs),flush=True)
            exhausted=False; break
        for g in attachments(d,bm,adj(17-d,hm),w):
            counts["attachments"]+=1
            if not local12(g): continue
            counts["locally valid"]+=1
            cm=canonical(g); cores.add(cm); dep[d].add(cm)
        if (ix+1)%100==0:
            print("core generation",d,ix+1,"of",len(jobs),"classes",len(dep[d]),
                  "elapsed",round(time.monotonic()-start,1),flush=True)
    print("94-core generation",d,"jobs",len(jobs),dict(counts),"classes",len(dep[d]),flush=True)
    if not exhausted: break

def save_json(name,obj):
    raw=json.dumps(obj,separators=(",",":")).encode()
    (dest/(name+".json.gz")).write_bytes(gzip.compress(raw,mtime=0))
    return sha256(raw).hexdigest()
ordered=sorted(cores)
print("94-core manifest",len(ordered),"generation complete",exhausted,
      save_json("cores",list(map(hex,ordered))),flush=True)
live=[]; add=0; checked=0
for m in ordered:
    if time.monotonic()-start>272: break
    p,a=ordertest(18,m)
    checked+=1; add+=a
    if p is not None: live.append((hex(m),hex(p)))
    if checked%500==0:
        print("94-core order tests",checked,"of",len(ordered),"SAT",len(live),
              "elapsed",round(time.monotonic()-start,1),flush=True)
print("94-core ordering census done",checked,"of",len(ordered),"orderable",len(live),
      "checked RUP additions",add,"manifest",save_json("live",live),flush=True)
print("orderable canonical and ordered certificates",live if len(live)<=100 else live[:30],
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
