```python
import itertools as it, time, math
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22

start=time.monotonic()
S=(1,1,2,3)
P=[p for p in it.product(*(range(s+1) for s in S)) if p.count(0)==1]
ALL=(1<<17)-1
def ids(m): return [i for i in range(17) if m>>i&1]
K=[sum(1<<j for j,q in enumerate(P) if all(x+y+1>s for x,y,s in zip(p,q,S))) for p in P]
DWN=[sum(1<<j for j,q in enumerate(P) if all(x>=y for x,y in zip(p,q))) for p in P]
def image(m,R):
    o=0
    for i in ids(m): o|=R[i]
    return o
def down(m): return image(m,DWN)
def acc(m): return image(m,K)
def frontier(ms):
    ds=sorted({down(m) for m in ms},key=int.bit_count); f=[]
    for d in ds:
        if not any(d&t==t for t in f): f.append(d)
    return tuple(sorted(f))

# Exact output from the exhaustive leaf and recursive searches, respectively.
leaves=set(map(int,'''455 1755 2015 3575 3900 4030 4095 8126 8191 8647 11702 11767 12287 16318 16383 18854 19764 25811 26331 27696 27956 28086 28151 28216 28606 28671 32312 32702 32767 34783 36863 42975 44470 45055 47071 49086 49151 56303 60919 61374 61439 63455 65470 65535 69566 69631 73727 75418 75483 77498 77563 77758 77823 81594 81854 81919 87641 87771 88941 89656 89721 91282 91867 92062 92647 93232 93362 93622 93752 94012 94142 94207 95053 95183 95898 95963 96158 96223 97133 97263 97848 97978 98043 98108 98173 98238 98303 100319 102334 102399 105325 106495 107991 110006 110071 110526 110591 112607 114557 114622 114687 117223 118198 118588 118783 121709 121839 122749 122879 124375 124830 126390 126455 126910 126975 127951 128926 128991 129966 130031 130876 130941 131006 131071'''.split()))
internal=set(map(int,'''1755 2015 4095 8191 9427 11702 11767 12222 12287 16058 16318 16383 24575 25616 25811 26331 27696 28086 28151 28216 28476 28606 28671 32312 32572 32702 32767 34783 36863 44470 45055 47071 47086 49091 49151 57343 60854 60919 61374 61439 63455 65470 65535 69631 73727 75418 75483 77368 77498 77758 77823 81594 81659 81854 81919 86015 90046 90111 91867 92062 92127 93622 93687 93752 93882 93947 94012 94077 94142 94207 94728 95898 95963 96158 96223 97263 97848 97978 98043 98108 98173 98238 98303 100319 102334 102399 105325 106495 108511 110006 110071 110526 110591 112607 114557 114622 114687 118198 118718 118783 121709 121839 122749 122879 124830 124895 125350 125415 126390 126455 126910 126975 127951 128991 130031 130876 130941 131006 131071'''.split()))
internal.difference_update((47086,49091)); internal.add(49086)
assert len(leaves)==124 and len(internal)==118
known=leaves|internal
print("Distinct exact sets in completed library:",len(known))
F=frontier(known)
print("Minimal downward closures:",[(d,[m for m in sorted(known) if down(m)==d]) for d in F])
print("Compatible pairs of minimal types:",[(a,b) for a,b in it.combinations_with_replacement(F,2) if acc(a)&b],flush=True)

# Include adjacent child or output ports by subdividing the SAME core edge
# more than once. In particular two children whose central sites are adjacent
# may not both have D at their roots. A child D at such a site is also at
# distance 2 from an adjacent output; it cannot be ignored in that profile.
def ung(s): return nx.from_graph6_bytes(s.encode())
def edges(g): return sorted(tuple(sorted(e)) for e in g.edges())
def expansion(g,es):
    h=g.copy()
    for e in set(es):
        u,v=e; h.remove_edge(u,v)
        path=[u]+[len(g)+j for j,a in enumerate(es) if a==e]+[v]
        nx.add_path(h,path)
    return h
def X(v,c): return 4*v+c+1
def formula(g):
    ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3)); cs=[]
    for v,row in ds.items():
        vs=[X(v,c) for c in range(4)]
        cs.append(vs);cs.extend([-a,-b] for a,b in it.combinations(vs,2))
        for w,d in row.items():
            if w>v: cs.extend([-vs[c],-X(w,c)] for c,s in enumerate(S) if d<=s)
    return cs,ds
class Transfer:
    def __init__(self,h,r,sites):
        cs,self.ds=formula(h);self.top=4*len(h)
        self.s=Minisat22(bootstrap_with=cs);self.sites=sites;self.gs={}
        dswitch=[self.new() for v in sites]
        self.sw=dswitch
        for i,j in it.combinations(range(len(sites)),2):
            if h.has_edge(sites[i],sites[j]):self.s.add_clause([-dswitch[i],-dswitch[j]])
        self.pts=[self.profiles(v,()) for v in sites]
        self.root=self.profiles(r,[dswitch[i] for i,v in enumerate(sites) if h.has_edge(r,v)])
    def new(self):
        self.top+=1
        return self.top
    def profiles(self,r,adjD):
        tests=[]
        for c,s in enumerate(S):
            for t in range(1,s+1):
                if t==1:z=-X(r,c)
                else:
                    z=self.new()
                    vs=[X(v,c) for v,d in self.ds[r].items() if d<t]
                    if (c,t)==(3,3):vs.extend(adjD)
                    self.s.append_formula([[-z,-v] for v in vs]+[[z]+vs])
                tests.append((c,t,z))
        return [[z if p[c]>=t else -z for c,t,z in tests] for p in P]
    def guard(self,i,m):
        if (i,m) not in self.gs:
            z=self.new();self.gs[i,m]=z;d=self.sw[i]
            for a,l in ((acc(m&32767),d),(acc(m&98304),-d)):
                for j in ids(ALL^a):
                    self.s.add_clause([-z,l]+[-v for v in self.pts[i][j]])
        return self.gs[i,m]
    def mask(self,ms):
        ass=[self.guard(i,m) for i,m in enumerate(ms)];out=0
        for i in (0,1,2,3,4,5,12,13,14,15,16):
            if self.s.solve(assumptions=ass+self.root[i]):
                out|=1<<i
                if i<6:out|=1<<(i+6)
        return out

# Cross-check the adjacent-port abstraction against full sewn-graph SAT.
def leaf(s,e):
    g=ung(s);return expansion(g,(e,)),len(g)
L1=leaf('ENqg',(0,3))
L2=leaf('KJ?kcS?QK@?d',(4,7))
def direct(g,r):
    cs,ds=formula(g);m=0
    for i,p in enumerate(P):
        ext=[]
        for c,(v,s) in enumerate(zip(p,S)):
            ext.extend([-X(w,c)] for w,d in ds[r].items() if d<v)
            if v<s:ext.append([X(w,c) for w,d in ds[r].items() if d==v])
        with Minisat22(bootstrap_with=cs+ext) as q:
            if q.solve():m|=1<<i
    return m
lm=[direct(*L1),direct(*L2)]
ctr=0
for es in (((0,1),(0,1)),((0,1),(0,1),(0,1)),((0,1),(0,1),(0,2))):
    h=expansion(nx.complete_graph(4),es)
    for r in range(4,len(h)):
        ss=[v for v in range(4,len(h)) if v!=r];t=Transfer(h,r,ss)
        for jj in it.product(range(2),repeat=len(ss)):
            assembled=h.copy()
            for v,j in zip(ss,jj):
                g,u=(L1,L2)[j];off=len(assembled);assembled=nx.disjoint_union(assembled,g)
                assembled.add_edge(v,off+u)
            assert direct(assembled,r)==t.mask(tuple(lm[j] for j in jj))
            ctr+=1
        t.s.delete()
print("Independently checked adjacent-port transfers:",ctr,flush=True)

cores='''C~ ENqg GFQkRC IFOkPECOW KJ?kcS?QK@?d KIOgcUC_`_?F KJ?g_UC_kAH@
IIOkcUCKG IJOKcUCHG IIQgcUAKG IJQcCSQBG IJ_GYM_cG IL_GYM_SG
KJOGcSC_k@C` KJOGcUC?k?c` KBOgcUCOKCCB KBOkcSCOK@CB KBOkcS?WK@?d K@OkcU?WI_?d KJ?gCUCQKCAP KJ?gcECQKC@H KJ?CcUCHIO@` KHOgcECA[CI@ KJOcCQC?wc@` KBQg_UAGKAGB KJQcCSQ?GO_b
MBOg_SC_kAG@_GG@_ MB?g_U?_kAK@Q?@G_ MAOg_UC_k?K@K??Q_ MBOg_AC_kAK@AO?o_ M@Og_UC_cAI@W??K_ MBOg_S?_kA?d_GW?_ MBOgcSC?k@C@_CO@_ MAOgcSC_g@K@_AK?_ MBOgcS?_k@C@O@@G_ MBOgCUC?g?k@_AC__ MAOgcUC?c?k@K??K_ MBOGcUCGK?GBH??a_ M@OKcSCWK@C@S?@@_ M@OkcS?WK@?DS?@@_ MJ?ccC?QK@?dB?AO_
OAOg_SC_kA?C_@W?e???X O@Og_SC_cAK@_GC?g?G@` O@Og_UC_GAC@_AS?g?_C` O@Og_UC?cAA@_CW?g?_@`'''.split()
assert len(set(cores))==len(cores)
history={m:('previous',m) for m in known}
for depth in range(1,6):
    F=frontier(known);bot=ALL
    for f in F:bot&=f
    representatives={f:next(m for m in sorted(known) if down(m)==f) for f in F}
    tally=Counter();outside=set();new=set()
    for cg,s in enumerate(cores,1):
        g=ung(s);n=len(g);E=edges(g)
        for e in E:
            placements=[(e,e),(e,e,e)]+[(e,e,f) for f in E if f!=e]
            for es in placements:
                h=expansion(g,es)
                for j in range(len(es)):
                    r=n+j;ss=[n+i for i in range(len(es)) if i!=j]
                    t=Transfer(h,r,ss);tally[len(es)]+=1
                    def check(prefix):
                        # A virtual child profile weakened coordinatewise from
                        # an attainable one never creates a spurious success:
                        # its root colour stays fixed and real distances improve.
                        ms=prefix+(bot,)*(len(ss)-len(prefix))
                        actual=t.mask(ms); d=down(actual);tally['queries']+=1
                        if any(d&f==f for f in F):return
                        if len(prefix)<len(ss):
                            for f in F:check(prefix+(representatives[f],))
                            return
                        outside.add(actual)
                        if actual not in history:
                            history[actual]=(s,es,j,prefix);new.add(actual)
                            print("New nondominated candidate",actual,"profiles",[P[z] for z in ids(actual)],
                                  "recipe",history[actual],flush=True)
                    check(())
                    t.s.delete()
        if cg%10==0:print("Core",cg,"elapsed",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>245:break
    print("Round",depth,"cores",cg,"rooted placements",{k:tally[k] for k in (2,3)},
          "queries",tally['queries'],"outside old invariant",sorted(outside),flush=True)
    known.update(outside)
    bad=[(m,n) for m,n in it.combinations_with_replacement(sorted(known),2) if not acc(m)&n]
    if bad:
        print("INCOMPATIBLE",[(a,b,history[a],history[b]) for a,b in bad[:4]],flush=True)
        break
    if not new or cg<len(cores):break
print("Final minimal downward closures:",frontier(known),"elapsed",round(time.monotonic()-start,2))
```
