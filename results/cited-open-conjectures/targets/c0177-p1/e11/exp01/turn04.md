```python
# Can an arbitrary continuation be reduced to a shorter word? Test port-labelled
# simulation by the pentagon. A successful simulation is valid for EVERY suffix,
# not just for the 104 caps. Also test weaker pentagon templates separately.
import itertools, time
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22

codes=r"""Dhc FTpAG F]_IG F[UAG Hko`G_P HNaI?C` HN_GKD_ Hdp?HCo H}GGGCP Jxd?oG@?GG_ J{CZ?O@?GG_ Jr`oOC@?GO_ Jr`_gO@?GO_ Jr`PGO@?GO_ Jr@sOO@?GO_ Jb`t?O@?GO_ Jhf__C@?GO_ Jhf@?C@@Go? J@dECH_H?o? JtT_OC@?GG_ JtPg_C@?GO_ JtPHG_@?GO_ JtOi?C@@Go? JlU_OC@?GG_ Lk_GaK_?H?aOB? LhoGdCQ@??_@@@ LhD@G]??G?o@E? LIo`KMGC??_@C@ LIo`G]?_G_?@C@ LpQO`XG?_?_@?` LIc`Iq??G?o@@_ LIc`IM??G?o@E? LPq?jHGC??_@?` Lgogl_O?G?_@?` LgoGK_cGOcA??` Lg_gl`??G?`@C_ L_ogl`??G?c@C_ LgOGka?AHGCGC_ Lgogl?O?G?a@?o Lgo_lCO?G?a@B? LgogLCO?G?a@C_ LgoglCO?G?_@C@ LgogkC`C??_@C@ Lg_glDGC??_@C@ L_oglD_C??_@C@ LgOglEGC??_@C@ LxOWSgA?G?_@?` LxOWS_D?_?_@?` LxOWCgI?_?_@?` LxOOSgK?_?_@?` LxOWSGP?_?_@?` LxOWSGO?GA_O?` LwOWSgo?_?_@?` LwOWSg_?G__O?` LHFED_G?G?`@@_ LHFEL_G?G?_@A@ LHFEL?PA??_@A@ LHBEL_WA??_@A@ LHFEK_`A??_@A@ LHFCL`AA??_@A@ L@FEL`_A??_@A@ LLJKAoA?G?_@?` LLJKA_H?_?_@?` LLJCAoK?_?_@?` LLJGAqA?_?_@?` LLHKAqC?_?_@?` LHFELOO?G?_@A@ LHBELOWC??_@A@ LHBELOOAG_?@A@ LHFEKO_?W_?@A@ LxU?GsC?G?_@?` LxU??sE@??_@?` LxQ?GsO?G?`@@_ LwU?GcoA??_H@_ LwU?Gs_?G?a@@_ LFw_MCC?G?_@?` LCO_MEGS@_D?@_ LMo`KoC?G?_@?` LhEM`OC?G?_@?P LhEM`GG?G?_@?P LhEE@?QB?Q?_?P LhEM@GO?G?_PAO LhEM@WO?G?_@?` LhEM?W`C??_@?` LgEM?WoG?Aa??` LgEM`G_?G_`??P LgEM`W_?G?_@C@ L_AM?X_K@AB?C_ LgCM`YCG??_@C@ LgCM`Y??G?_`K? LhCM`Y??G?_@@@ LlO[PGA?G?_@?P LlO[PCC?G?_@?P LkO[@KoA??_@?` LkOC@CoD?W@O@O LMs`KGA?G?_@?P LMs`CKC?G?_@?` LMs_CCa@??_P@O LEs`KL??G?_@G@ LlgGiGA?G?_@?P Llg?iKG?G?_@@@ Ll_GiK_?G?_@A@ LhELQ_C?G?_@?P LhAKA?aE?a@O@O""".split()
gs=[nx.from_graph6_bytes(s.encode()) for s in codes]
assert len(gs)==len(set(codes))==104
pairs=list(itertools.combinations(range(5),2))
P=nx.cycle_graph(5)
rad=(1,1,2,3)
def var(u,c): return 4*u+c+1
def distances(g): return dict(nx.all_pairs_shortest_path_length(g,cutoff=3))
def cnf(g,ds):
    for u in g:
        yield [var(u,c) for c in range(4)]
        for a,b in itertools.combinations(range(4),2):
            yield [-var(u,a),-var(u,b)]
        for v,d in ds[u].items():
            if v<u:
                for c,r in enumerate(rad):
                    if d<=r: yield [-var(u,c),-var(v,c)]
def profiles():
    dp=distances(P)
    for w in itertools.product(range(4),repeat=5):
        if next((a for a in w if a<2),0)!=0: continue
        if any(w[i]==w[j] and dp[i][j]<=rad[w[i]] for i,j in pairs): continue
        yield tuple((c,min([2]+[dp[i][j] for j in P if w[j]==2]),
                     min([3]+[dp[i][j] for j in P if w[j]==3])) for i,c in enumerate(w))
rows=list(profiles())
# Only twelve undirected labelled cycles, accounting also for A/B symmetry.
cycles=[(0,*q) for q in itertools.permutations(range(1,5)) if q[0]<q[-1]]
templates={
    'full':rows,
    'CD': [s for s in rows if {2,3}<={a for a,b,c in s}],
    'CD-near':[s for s in rows if any(s[i][0]==2 and s[(i+k)%5][0]==3
                                      for i in P for k in (-1,1))],
    'CD-far':[s for s in rows if any(s[i][0]==2 and s[(i+k)%5][0]==3
                                     for i in P for k in (-2,2))],
}
# A relaxed but valid lower guarantee on the distance from old D's.
# This may allow a simulation even when an actual D-free pentagon cannot
# be simulated: test what the relaxed template ITSELF can certify below.
for name in list(templates):
    templates[name+'-D2']=[tuple((a,b,min(c,2)) for a,b,c in s) for s in templates[name]]
print("A/B-reduced template sizes", {k:len(v) for k,v in templates.items()},flush=True)

def grow(g,p,op):
    if op is None:return g,p
    h=g.copy();i,j=op;n=len(h)
    h.add_edges_from(((p[i],n),(n,n+1),(n+1,p[j])))
    t=list(p);t[i]=n;t[j]=n+1
    return h,t

def simulations(g,p):
    ds=distances(g)
    adj={(i,j) for i,j in pairs if g.has_edge(p[i],p[j])}
    masks=[{tuple(sorted((q[i],q[(i+1)%5]))) for i in P} for q in cycles]
    wins=set()
    with Minisat22(bootstrap_with=cnf(g,ds)) as sol:
        cache={}
        lit={}
        for i in range(5):
            for a in range(4):
                for b in range(3):
                    for c in range(4):
                        lit[i,a,b,c]=(var(p[i],a),)+tuple(-var(u,h) for h,r in ((2,b),(3,c))
                                                         for u,d in ds[p[i]].items() if d<r)
        def realizes(row,q):
            # Canonicalize the low names on the actual ports, not the template.
            s=[None]*5
            for i,j in enumerate(q): s[j]=row[i]
            if next((a for a,b,c in s if a<2),0)==1:
                s=[(a^1 if a<2 else a,b,c) for a,b,c in s]
            s=tuple(s)
            if s not in cache:
                cache[s]=sol.solve(assumptions=[l for i,(a,b,c) in enumerate(s) for l in lit[i,a,b,c]])
            return cache[s]
        for q,edges in zip(cycles,masks):
            if not adj<=edges:continue
            for name,rs in templates.items():
                if name not in wins and all(realizes(row,q) for row in rs):
                    wins.add(name)
    return wins

# Test the transfer law for abstract signatures against an explicit graph
# obtained by attaching one rung to each possible port pair of a C5.
def transfer(s,i,j,edges):
    if s[i][0]==s[j][0]==3:return
    def allowed(k,h,c):
        if c<2:return s[k][0]!=c
        return s[k][c-1]>=rad[c] and s[h][c-1]>=rad[c]-1
    for a,b in itertools.permutations(range(4),2):
        if not (allowed(i,j,a) and allowed(j,i,b)):continue
        row=[]
        for k in range(5):
            if k in (i,j):
                u,v,h,t=(i,j,a,b) if k==i else (j,i,b,a)
                row.append((h,*[min(rad[c],s[u][c-1]+1,s[v][c-1]+2,
                                     0 if h==c else 99,1 if t==c else 99) for c in (2,3)]))
            else:
                du=2 if tuple(sorted((k,i))) in edges else 3
                dv=2 if tuple(sorted((k,j))) in edges else 3
                row.append((s[k][0],*[min(s[k][c-1],du if a==c else 99,
                                           dv if b==c else 99) for c in (2,3)]))
        yield tuple(row)

pe={tuple(sorted(e)) for e in P.edges}
def swap(s):
    return tuple((a^1 if a<2 else a,b,c) for a,b,c in s)
def acceptable(s,t,perm,le,re):
    for i,j in enumerate(perm):
        a,b,c=s[i];x,y,z=t[j]
        if a==x or b+y<2 or c+z<3:return False
    if any(t[perm[i]][0]==t[perm[j]][0]==3 for i,j in le):return False
    return not any(s[i][0]==s[j][0]==3 and tuple(sorted((perm[i],perm[j]))) in re for i,j in pairs)

allperm=list(itertools.permutations(range(5)))
for name,rs in templates.items():
    rs=set(rs)|{swap(s) for s in rs}
    res=[]
    for op in [(0,1),(0,2)]:
        i,j=op
        E={e for e in pe if not set(op).intersection(e)}|{op}
        ts={t for s in rs for t in transfer(s,i,j,pe)}
        # Can one grow the template, then use an identical template again?
        subs=False
        for q in cycles:
            if not E<={tuple(sorted((q[k],q[(k+1)%5]))) for k in P}: continue
            if all(any(all(t[q[k]][0]==s[k][0] and t[q[k]][1]>=s[k][1] and t[q[k]][2]>=s[k][2]
                           for k in P) for t in ts) for s in rs):subs=True;break
        count=sum(any(acceptable(t,s,p,E,pe) for t in ts for s in rs) for p in allperm)
        res.append((op,len(ts),subs,count))
    print("template step (op,profiles,self-simulates,accepted/120)",name,res,flush=True)

st=time.monotonic(); broken={}
for depth,ops in [(0,[None]),(1,pairs)]:
    hit=Counter()
    for code,g in zip(codes,gs):
        p=sorted(u for u,d in g.degree() if d==2)
        for op in ops:
            s=simulations(*grow(g,p,op))
            hit.update(s)
            for k in templates:
                if k not in s:broken.setdefault((depth,k),(code,op))
    print("depth",depth,"pieces",104*len(ops),"simulating each template",
          {k:hit[k] for k in templates},"seconds",round(time.monotonic()-st,2),flush=True)
print("first failures",broken)
```
