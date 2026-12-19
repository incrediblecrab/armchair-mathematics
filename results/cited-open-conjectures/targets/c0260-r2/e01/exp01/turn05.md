```python
import ctypes as C
import itertools as I
import shutil
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import networkx as nx
from pysat.solvers import Solver

start = time.monotonic()
seeds = [
    'kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W',
    'kgAQpW??G?_????H?Ao?U?G??A???K??C??H??A???G???QA??E???J????????@G???C?G???????????@G????U????Ao???@??????O?????@C?????_????@G?????O?????@??????AO?G????o?????@W',
    'k`c?@GUAo??@O@??????Q?@W?Ao?????C?G@??G???????Q???U???J???O????O????C_???G???@G???@?????O????AOC???B?????UO???????????o?????GG???????O?????????AO?????Ao?????@W',
]
perms = list(I.permutations(range(4)))
def tick():
    if time.monotonic()-start > 274:
        raise TimeoutError

def rows(g):
    return [sum(1 << w for w in g[v]) for v in range(len(g))]
def vertices(mask):
    while mask:
        b = mask & -mask
        mask -= b
        yield b.bit_length()-1
def factors(a, excluded=0):
    n = len(a)
    mate = [0]*n
    def rec(m):
        if not m:
            left = (1 << n)-1
            comps = []
            while left:
                todo = left & -left
                comp = todo
                while todo:
                    t = todo & -todo
                    todo -= t
                    u = t.bit_length()-1
                    new = a[u] & ~mate[u] & ~comp
                    todo |= new
                    comp |= new
                comps.append(comp)
                left ^= comp
            yield comps, mate
            return
        t = m & -m
        u = t.bit_length()-1
        ns = a[u] & m
        while ns:
            b = ns & -ns
            ns -= b
            v = b.bit_length()-1
            mate[u],mate[v] = b,t
            yield from rec(m^b^t)
    yield from rec(((1 << n)-1)^excluded)

# A four-pole profile records the paired active terminals, parity of each
# internal path length, and minimum count of closed odd cycles (truncated at 3).
pairs = list(I.combinations(range(4),2))
def state(paths):
    return sum(1 << (2*pairs.index(tuple(sorted((u,v))))+b) for u,v,b in paths)
def pyprofile(a,p):
    d = {}
    for active in range(16):
        if active.bit_count()%2: continue
        off = [p[i] for i in range(4) if not active>>i&1]
        if len(set(off))!=len(off): continue
        for comps,_ in factors(a,sum(1<<v for v in off)):
            paths=[]; odd=0
            for c in comps:
                ends=[i for i in range(4) if active>>i&1 and c>>p[i]&1]
                if ends:
                    assert len(ends)==2
                    paths.append((*ends,(c.bit_count()-1)%2))
                else: odd += c.bit_count()%2
            k=state(paths)
            if odd<=2: d[k]=min(d.get(k,3),odd)
    return tuple(sorted(d.items()))

# Optional native accelerator for the same perfect-matching enumeration.
# Every retained graph is independently re-enumerated in Python.
src = r'''
#include <stdint.h>
#include <string.h>
typedef uint64_t U;
static U A[44],mate[44],full;
static unsigned char *res;
static int P[4],active,closed,hit;
static int count(U x){return __builtin_popcountll(x);}
static int idx(U x){return __builtin_ctzll(x);}
static void rec(U m){
    if(hit)return;
    if(m){
        U t=0,ns=0,left=m; int best=5;
        while(left){
            U b=left&-left; left-=b;
            U s=A[idx(b)]&m; int d=count(s);
            if(!d)return;
            if(d<best){best=d;t=b;ns=s;if(d==1)break;}
        }
        int u=idx(t);
        while(ns&&!hit){
            U b=ns&-ns; ns-=b; mate[u]=b;mate[idx(b)]=t;
            rec(m^b^t);
        }
        return;
    }
    U left=full; int odd=0,key=0;
    while(left){
        U todo=left&-left,comp=todo;
        while(todo){
            U t=todo&-todo;todo-=t;int u=idx(t);
            U z=A[u]&~mate[u]&~comp;todo|=z;comp|=z;
        }
        left^=comp;
        int i=-1,j=-1;
        if(!closed)for(int k=0;k<4;k++)if((active>>k&1)&&(comp>>P[k]&1)){
            if(i<0)i=k;else j=k;
        }
        if(i<0){odd+=count(comp)&1;if(odd>2)return;}
        else{
            if(j<0)return;
            int ix=i*(7-i)/2+(j-i-1);
            key|=1<<(2*ix+((count(comp)-1)&1));
        }
    }
    if(closed)hit=1;
    else if(odd<res[key])res[key]=odd;
}
int run(int n,U *adj,int *p,unsigned char *out){
    memcpy(A,adj,n*sizeof(U));full=((U)1<<n)-1;hit=0;closed=!p;res=out;
    if(closed){memset(mate,0,sizeof(mate));rec(full);return hit;}
    memcpy(P,p,4*sizeof(int));memset(out,3,4096);
    for(active=0;active<16;active++){
        if(count(active)&1)continue;
        U off=0;
        for(int i=0;i<4;i++)if(!(active>>i&1))off|=(U)1<<P[i];
        if(count(off)!=4-count(active))continue;
        memset(mate,0,sizeof(mate));rec(full^off);
    }
    return 0;
}
'''
def native():
    cc=shutil.which("cc") or shutil.which("gcc")
    if not cc: return None
    with tempfile.TemporaryDirectory() as td:
        lib=Path(td)/"factors.so"
        r=subprocess.run([cc,"-O3","-shared","-fPIC","-x","c","-","-o",str(lib)],
                         input=src,text=True,capture_output=True)
        if r.returncode:
            print("native accelerator unavailable:",r.stderr[:150],flush=True)
            return None
        fn=C.CDLL(str(lib)).run
        fn.argtypes=[C.c_int,C.POINTER(C.c_uint64),C.POINTER(C.c_int),C.POINTER(C.c_ubyte)]
        fn.restype=C.c_int
        return fn
fast=native()
def profile(g,p):
    a=rows(g)
    if not fast: return pyprofile(a,p)
    out=(C.c_ubyte*4096)()
    fast(len(g),(C.c_uint64*len(g))(*a),(C.c_int*4)(*p),out)
    return tuple((i,k) for i,k in enumerate(out) if k<3)
def low(a):
    if fast:
        return bool(fast(44,(C.c_uint64*44)(*a),None,None))
    return any(sum(c.bit_count()%2 for c in comps)<=2 for comps,_ in factors(a))

def cuts(g, four=False):
    es=sorted(tuple(sorted(e)) for e in g.edges())
    n=len(g); adj=[[] for _ in range(n)]
    for k,(u,v) in enumerate(es):
        adj[u].append((v,k)); adj[v].append((u,k))
    order=[0]; par={0:(0,-1)}
    for v in order:
        for w,k in adj[v]:
            if w not in par: par[w]=(v,k); order.append(w)
    if len(order)!=n: return False
    tree={k for w,k in par.values()}; col=[0]*len(es); acc=[0]*n
    for k,(v,w) in enumerate(es):
        if k not in tree:
            col[k]=1<<k; acc[v]^=col[k]; acc[w]^=col[k]
    for v in order[:0:-1]:
        w,k=par[v]; col[k]=acc[v]; acc[w]^=acc[v]
    idx={x:i for i,x in enumerate(col)}
    if 0 in idx or len(idx)!=len(es): return False
    stars={tuple(sorted(k for w,k in a)) for a in adj if len(a)==3}
    seen=defaultdict(list); out=[]
    for i,j in I.combinations(range(len(es)),2):
        x=col[i]^col[j]; k=idx.get(x,-1)
        if k>j and (i,j,k) not in stars: return False
        if four:
            for a,b in seen[x]:
                if b<i: out.append([es[q] for q in (a,b,i,j)])
            seen[x].append((i,j))
    return out if four else True

def invariant(g):
    # Rooted distance/degree counts also give VF2 a useful vertex label.
    for u,ds in nx.all_pairs_shortest_path_length(g):
        g.nodes[u]["sig"]=tuple(sorted(Counter((d,g.degree(v)) for v,d in ds.items()).items()))
    return tuple(sorted(g.nodes[v]["sig"] for v in g))
def iso(g,h):
    if hasattr(nx,"vf2pp_is_isomorphic"):
        return nx.vf2pp_is_isomorphic(g,h,node_label="sig")
    return nx.is_isomorphic(g,h,node_match=lambda a,b:a["sig"]==b["sig"])

def certify(g):
    es=sorted(tuple(sorted(e)) for e in g.edges()); ix={e:i for i,e in enumerate(es)}
    lg=nx.line_graph(g); clauses=[]
    for i in range(66):
        r=list(range(6*i+1,6*i+7)); clauses.append(r)
        clauses.extend([-x,-y] for x,y in I.combinations(r,2))
    for e in lg:
        i=ix[tuple(sorted(e))]
        for f,d in nx.single_source_shortest_path_length(lg,e,cutoff=2).items():
            j=ix[tuple(sorted(f))]
            if j>i:
                for c in range(0 if d==1 else 2,6):
                    clauses.append([-(6*i+c+1),-(6*j+c+1)])
    with Solver(name="g4",bootstrap_with=clauses,with_proof=True) as s:
        if s.solve():
            model=set(s.get_model())
        else:
            proof=s.get_proof()
            # Check each addition by independent reverse unit propagation.
            # Ignoring deletions is sound for a RUP-only proof.
            db=list(clauses); empty=False
            for line in proof:
                if line.startswith("d"): continue
                q=[int(x) for x in line.split() if int(x)]
                assigned={-x for x in q}
                conflict=any(-x in assigned for x in assigned)
                while not conflict:
                    changed=False
                    for clause in db:
                        if any(x in assigned for x in clause): continue
                        un=[x for x in clause if -x not in assigned]
                        if not un: conflict=True; break
                        if len(un)==1:
                            assigned.add(un[0]); changed=True
                    if not changed: break
                assert conflict,"non-RUP proof step; no certified counterexample"
                db.append(q); empty |= not q
            assert empty
            return "CHECKED-UNSAT"
    cs=[next(c for c in range(6) if 6*i+c+1 in model) for i in range(66)]
    for (i,e),(j,f) in I.combinations(enumerate(es),2):
        if cs[i]!=cs[j]: continue
        assert set(e).isdisjoint(f)
        assert cs[i]<2 or not any(g.has_edge(x,y) for x in e for y in f)
    return ''.join(map(str,cs))

known=defaultdict(list); graphs=[]; stats=Counter()
def offer(g,origin):
    tick()
    assert len(g)==44 and all(d==3 for _,d in g.degree())
    if not cuts(g): return
    key=invariant(g)
    if any(iso(g,h) for h in known[key]): return
    hist=Counter(sum(c.bit_count()%2 for c in cs) for cs,_ in factors(rows(g)))
    if not hist or min(hist)!=4: return
    known[key].append(g); graphs.append(g)
    g6=nx.to_graph6_bytes(g,nodelist=list(range(44)),header=False).strip().decode()
    print("TARGET",len(graphs),origin,repr(g6),"2-factors",dict(sorted(hist.items())),
          flush=True)
    cert=certify(g)
    print("CERT",len(graphs),cert,flush=True)
    if cert=="CHECKED-UNSAT": raise SystemExit

@lru_cache(None)
def pathdata(k):
    return tuple((i,j,b) for t,(i,j) in enumerate(pairs) for b in (0,1) if k>>(2*t+b)&1)
@lru_cache(None)
def blocked(s):
    out=set()
    for k,x in s:
        p=pathdata(k)
        active=sorted(i for i,j,b in p)+sorted(j for i,j,b in p)
        for size in (0,1,2):
            if 2*size!=len(active): continue
            for ps in I.combinations(pairs,size):
                if sorted(i for e in ps for i in e)!=sorted(active): continue
                for bs in I.product((0,1),repeat=size):
                    q=[(*e,b) for e,b in zip(ps,bs)]
                    # The 0, 2, or 4 cross-edges contribute even total
                    # length. Each closed component uses two or four of them.
                    if size==2 and {(i,j) for i,j,b in p}==set(ps):
                        y=sum(b^next(c for i,j,c in q if (i,j)==(u,v)) for u,v,b in p)
                    else: y=(sum(b for _,_,b in p)+sum(bs))%2
                    for d in range(3-x-y): out.add((state(q),d))
    return frozenset(out)

bank=defaultdict(list); poleidx=defaultdict(list)
def pole(g,p,source):
    tick()
    # Canonical port ordering isn't needed: all 24 bijections are tried.
    keep=sorted(g)
    rem={v:i for i,v in enumerate(keep)}
    h=nx.Graph(); h.add_nodes_from(range(len(g)))
    h.add_edges_from((rem[u],rem[v]) for u,v in g.edges())
    p=tuple(rem[v] for v in p)
    if any(h.degree(v)+p.count(v)!=3 for v in h): return
    if not nx.is_connected(h): return
    k=(len(h),invariant(h))
    if any(iso(h,z) for z in poleidx[k]): return
    poleidx[k].append(h)
    s=profile(h,p)
    if stats["poles"] < 6: assert s==pyprofile(rows(h),p)
    entries=[]
    for a in perms:
        q=tuple(p[a.index(i)] for i in range(4))
        sig=frozenset((state([(a[i],a[j],b) for i,j,b in pathdata(key)]),d) for key,d in s)
        if (q,sig) not in entries: entries.append((q,sig))
    bank[len(h)].append((h,entries))
    stats["poles"]+=1
    bad=blocked(s)
    for z,orientations in bank[44-len(h)]:
        for q,sig in orientations:
            if bad & sig: continue
            n=len(h); f=nx.Graph(); f.add_nodes_from(range(44))
            f.add_edges_from(h.edges())
            f.add_edges_from((n+u,n+v) for u,v in z.edges())
            f.add_edges_from((p[i],n+q[i]) for i in range(4))
            if f.number_of_edges()==66:
                stats["profile joins"]+=1
                offer(f,source+" 4-join")

def harvest(g):
    for edges in cuts(g,True):
        h=g.copy(); h.remove_edges_from(edges)
        comp=list(nx.connected_components(h))
        assert len(comp)==2
        if min(map(len,comp))<=2: continue
        for vs in comp:
            p=tuple(u if u in vs else v for u,v in edges)
            assert all((u in vs)!=(v in vs) for u,v in edges)
            pole(h.subgraph(vs),p,"harvest")

def subpoles(g,tag):
    for u,v in g.edges():
        vs=set(g)-{u,v}
        p=[w for x in (u,v) for w in g[x] if w in vs]
        pole(g.subgraph(vs),p,tag)
    for e,f in I.combinations(g.edges(),2):
        if len(set(e+f))!=4: continue
        h=g.copy(); h.remove_edges_from((e,f))
        pole(h,e+f,tag)

def switched(a,old,new,tag):
    if any(a[u]>>v&1 for u,v in new): return
    b=a.copy()
    for u,v in (*old,*new): b[u]^=1<<v; b[v]^=1<<u
    if any(b[u]&b[v] for u,v in new): return
    stats[tag+" exact oddness screens"]+=1
    if low(b): return
    g=nx.Graph(); g.add_nodes_from(range(44))
    g.add_edges_from((u,v) for u,ar in enumerate(b) for v in vertices(ar) if u<v)
    offer(g,tag)

def switches(g,three):
    a=rows(g); es=sorted(tuple(sorted(e)) for e in g.edges()); ix={e:i for i,e in enumerate(es)}
    sep=[[0]*66 for _ in es] if three else None
    odds=[[0]*66 for _ in es] if three else [0]*66
    for ixm,(comps,mate) in enumerate(factors(a)):
        if sum(c.bit_count()%2 for c in comps)!=4: continue
        blocks=[]
        for comp in comps:
            if not three and not comp.bit_count()%2: continue
            ids=[ix[(v,w)] for v in vertices(comp) for w in vertices(a[v]&~mate[v]) if v<w]
            blocks.append((ids,comp.bit_count()%2))
        for (u,x),(v,y) in I.combinations(blocks,2):
            if three:
                bit=1<<ixm
                for i in u:
                    for j in v:
                        sep[i][j]|=bit; sep[j][i]|=bit
                        if x and y: odds[i][j]|=bit; odds[j][i]|=bit
            else:
                mv=sum(1<<j for j in v); mu=sum(1<<i for i in u)
                for i in u: odds[i]|=mv
                for j in v: odds[j]|=mu
    if not three:
        for i,j in I.combinations(range(66),2):
            if odds[i]>>j&1: continue
            (u,v),(x,y)=es[i],es[j]
            if len({u,v,x,y})!=4: continue
            for e,f in [((u,x),(v,y)),((u,y),(v,x))]:
                switched(a,(es[i],es[j]),(e,f),"2-switch")
        return
    for i,j,k in I.combinations(range(66),3):
        if k==65: tick()
        if sep[i][j]&sep[i][k]&sep[j][k]&(odds[i][j]|odds[i][k]|odds[j][k]): continue
        old=(es[i],es[j],es[k])
        if len(set(sum(old,())))!=6: continue
        for u,v in (old[0],old[0][::-1]):
            for x,y in (old[1],old[1][::-1]):
                for w,z in (old[2],old[2][::-1]):
                    switched(a,old,((v,x),(y,w),(z,u)),"3-switch")

try:
    for s in seeds: offer(nx.from_graph6_bytes(s.encode()),"seed")
    subpoles(nx.petersen_graph(),"Petersen")
    ng=ng3=0
    while True:
        while ng<len(graphs):
            tick()
            g=graphs[ng]; ng+=1
            harvest(g); switches(g,False)
            print("EXPANDED",ng,"of",len(graphs),"seconds",round(time.monotonic()-start,1),flush=True)
        if not stats["extra seeds"]:
            stats["extra seeds"]=1
            # Include the 22-vertex three-negator rings as further pole donors.
            P=nx.petersen_graph(); gone=(0,1,2); vs=sorted(set(P)-set(gone))
            p=[vs.index(w) for v in gone for w in sorted(P[v]) if w not in gone]
            for twist in (0,1):
                g=nx.empty_graph(22)
                for i in range(3):
                    g.add_edges_from((7*i+vs.index(u),7*i+vs.index(v)) for u,v in P.subgraph(vs).edges())
                    g.add_edge(21,7*i+p[2]); j=(i+1)%3
                    for k in (0,1): g.add_edge(7*i+p[3+k],7*j+p[k^(twist if i==2 else 0)])
                subpoles(g,"Loupekine")
            continue
        if ng3==len(graphs): break
        switches(graphs[ng3],True); ng3+=1
        print("THREE-EXPANDED",ng3,"of",len(graphs),flush=True)
except TimeoutError:
    print("time budget reached",flush=True)
print("TOTAL independently recognized nonisomorphic targets:",len(graphs),
      "statistics:",dict(stats),"native:",bool(fast),flush=True)
```
