```python
from itertools import combinations, permutations, product
from collections import Counter
from hashlib import sha256
from time import monotonic
import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(9)
X, Y = {1, 3, 4, 8}, {2, 5, 7}
E = [(u,v) for u in V for v in V if u != v and
     (u not in X or v not in Y or (u,v) == (1,5))]
M = len(E)
pid = E.index((1,5)) + 1

def mask(it):
    return sum(1 << x for x in it)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

# Independently verify the proposed attainer directly from its adjacency,
# testing strong connectivity itself after every arc and vertex deletion.
out = [646,1073,2211,336,266,324,416,108,25,134144,10752,82432,
       204808,136208,101376,86080,35328,61440]
G = nx.DiGraph()
G.add_nodes_from(range(18))
G.add_edges_from((u,v) for u,m in enumerate(out) for v in bits(m))
AB = sorted((u,v) for u,v in G.edges if u < 9 <= v)
BA = sorted((u,v) for u,v in G.edges if v < 9 <= u)
for D in (AB,BA):
    assert len(D) == len({u for u,v in D}) == len({v for u,v in D}) == 3
assert all(u-9 not in Y and v not in Y for u,v in BA)
planted = [(1,5),(14,10)]
def crossing(U,W):
    return {(u,v) for u,v in G.edges if u in U and v in W}

A, B = set(range(9)), set(range(9,18))
yb = {v+9 for v in Y}
assert crossing(A|B - set(),set()) == set()
assert crossing((A|B)-Y-{0,6},Y) == {planted[0]}
assert crossing(yb,(A|B)-yb-{9,15}) == {planted[1]}
for matching,L,R in ((AB,A,B),(BA,B,A)):
    for e in matching:
        deleted = {u for u,v in matching if (u,v)!=e}
        assert len(deleted)==2 and crossing(L-deleted,R) == {e}
degs = Counter((G.in_degree(u),G.out_degree(u)) for u in G)
assert all(min(d)>=3 and d!=(3,3) for d in degs)
heavy = {(u,v) for u,v in G.edges if G.out_degree(u)>3 and G.in_degree(v)>3}
assert set(planted) <= heavy
deletions = [s for q in range(3) for s in combinations(range(18),q)]
nfail = Counter()
for s in deletions:
    J = G.copy()
    J.remove_nodes_from(s)
    assert nx.is_strongly_connected(J)
    for u,v in list(J.edges):
        J.remove_edge(u,v)
        if not nx.is_strongly_connected(J):
            nfail[u,v] += 1
        J.add_edge(u,v)
bad = sorted(set(G.edges)-set(nfail))
assert len(bad)==8 and set(bad)<=heavy and len(deletions)==172
print("ATTAINER", "arcs",len(G.edges),"heavy",len(heavy),"critical",len(nfail),
      "critical heavy",len(heavy & set(nfail)),"degrees (in,out)",dict(degs),
      "matchings",AB,BA,"dispensable",bad,"connectivity 172/172",
      "histogram # failing deletion sets per arc",dict(sorted(Counter(nfail[e] for e in G.edges).items())),
      flush=True)

gs = []
for a,b,c in product(permutations((3,4,8)), permutations((0,6)), permutations((2,7))):
    g = list(V)
    for i,j in zip((3,4,8,0,6,2,7), a+b+c):
        g[i] = j
    gs.append((g, [mask(g[i] for i in bits(m)) for m in range(512)]))
orb = Counter()
for t in combinations(V,3):
    for h in combinations(sorted(set(V)-Y),3):
        T,H = mask(t),mask(h)
        orb[min((p[T],p[H]) for _,p in gs)] += 1
remaining = [(67,26),(67,73),(73,67),(73,73),(73,274),(73,280),(97,26),(97,73),
             (134,26),(134,73),(140,67),(140,73),(140,274),(140,280),(164,26),
             (164,73),(35,67),(35,280),(38,67),(38,280),(69,67),(69,280),(133,67),
             (133,280),(67,67),(67,280),(97,67),(97,280),(134,67),(134,280),
             (164,67),(164,280),(280,67)]
assert len(set(remaining))==33 and sum(orb[p] for p in remaining)==73
assert len(orb)==210 and sum(orb.values())==1680

raw = []
for K in range(512):
    if K.bit_count()>2:
        continue
    rem = 511^K
    U = (rem-1)&rem
    while U:
        W = rem^U
        C = mask(i for i,(u,v) in enumerate(E) if U>>u&1 and W>>v&1)
        if not C>>(pid-1)&1:
            raw.append((U,W,2-K.bit_count(),C))
        U = (U-1)&rem
rows = [mask(i for i,(a,b) in enumerate(E) if a==v) for v in V]
cols = [mask(i for i,(a,b) in enumerate(E) if b==v) for v in V]
oh = [M+1+i for i in V]
ih = [M+10+i for i in V]

def formula(T,H):
    cs = sorted({C for U,W,b,C in raw if min((T&U).bit_count(),(H&W).bit_count())<=b},
                key=lambda C:(C.bit_count(),C))
    contain = [0]*M
    for j,C in enumerate(cs):
        for i in bits(C):
            contain[i] |= 1<<j
    cuts,discard = [],0
    for j,C in enumerate(cs):
        if not discard>>j&1:
            cuts.append(C)
            sup = (1<<len(cs))-1
            for i in bits(C):
                sup &= contain[i]
            discard |= sup

    f = [[pid],[oh[1]],[ih[5]]]
    top = M+18
    tight = {}
    for v in V:
        f.append([oh[v],ih[v]])
        for end,supp,ports,hi,other,protected in (
            (0,rows[v],T,oh[v],ih[v],v==1),
            (1,cols[v],H,ih[v],oh[v],v==5)):
            ls = [i+1 for i in bits(supp)]
            q = 3-(ports>>v&1)
            f.extend(map(list,combinations(ls,len(ls)-q+1)))
            f.extend([-hi,*s] for s in combinations(ls,len(ls)-q))
            f.extend([hi,*(-x for x in s)] for s in combinations(ls,q+1))
            top+=1
            tight[end,v]=top
            f.append([-top,hi])
            if not protected:
                f.append([-top,-other])
            f.extend([-top,*(-x for x in s)] for s in combinations(ls,q+2))
    for g,p in gs:
        if p[T]!=T or p[H]!=H or g==list(V):
            continue
        xs=oh+ih+list(range(1,M+1))
        ys=[oh[g[v]] for v in V]+[ih[g[v]] for v in V]+[
            E.index((g[u],g[v]))+1 for u,v in E]
        prefix=[]
        for x,y in zip(xs,ys):
            if x!=y:
                f.append(prefix+[-x,y])
                top+=1
                f.append(prefix+[x,y,top])
                f.append(prefix+[-x,-y,top])
                prefix=[-top]
    f.extend([i+1 for i in bits(C)] for C in cuts)
    bad=[0]*M
    for i,(u,v) in enumerate(E):
        if i+1!=pid:
            top+=1
            bad[i]=top
            f.extend([[-top,i+1],[-top,oh[u]],[-top,ih[v]],
                      [-top,tight[0,u],tight[1,v]]])
    enc=CardEnc.atmost([x for x in bad if x], bound=3, top_id=top, encoding=1)
    f.extend(enc.clauses)
    top=enc.nv
    wit=[[] for _ in E]
    cache=[]
    with Minisat22(bootstrap_with=f) as probe:
        for C in cuts:
            do=[(r&~C).bit_count()+(T>>v&1) for v,r in enumerate(rows)]
            di=[(r&~C).bit_count()+(H>>v&1) for v,r in enumerate(cols)]
            if min(do+di)<3:
                continue
            for i in bits(C):
                u,v=E[i]
                if do[1]+(u==1)<4 or di[5]+(v==5)<4:
                    continue
                if any(do[w]+(w==u)==di[w]+(w==v)==3 for w in V):
                    continue
                neg=C^(1<<i)
                ass=[i+1,oh[u],ih[v]]+[-(j+1) for j in bits(neg)]
                ok,implied=probe.propagate(assumptions=ass)
                if not ok:
                    continue
                lits=set(implied+ass)
                pos=mask(x-1 for x in lits if 0<x<=M+18)
                minus=mask(-x-1 for x in lits if -M-18<=x<0)
                top+=1
                z=top
                wit[i].append(z)
                f.extend([-z,j+1] for j in bits(pos))
                f.extend([-z,-(j+1)] for j in bits(minus))
                f.append([z,*(-x for x in ass)])
                f.append([-z,-bad[i]])
                cache.append((i,z,pos,minus))
    for i,(u,v) in enumerate(E):
        if bad[i]:
            f.append([-(i+1),-oh[u],-ih[v],bad[i],*wit[i]])
    for i,z,pos,minus in cache:
        allowed=0
        for j,_,p,n in cache:
            if not (p&minus or n&pos):
                allowed |= 1<<j
        for j in bits(((1<<M)-1) & ~allowed & ~minus & ~(1<<(pid-1))):
            u,v=E[j]
            pre=(1<<j)|(1<<(oh[u]-1))|(1<<(ih[v]-1))
            if not pre&minus:
                f.append([-z,bad[j],*[-(k+1) for k in bits(pre&~pos)]])
    return f

digest=sha256()
checks=0
done=[]
for T,H in remaining:
    if monotonic()-start>255:
        break
    f=formula(T,H)
    with Glucose4(bootstrap_with=f,with_proof=True) as solver:
        solver.conf_budget(180000)
        ans=solver.solve_limited()
        if ans is not False:
            print("unexpected unresolved or SAT",T,H,ans,flush=True)
            continue
        digest.update(("%d %d\n"%(T,H)).encode())
        with Minisat22(bootstrap_with=f) as ck:
            for line in list(solver.get_proof())+["0"]:
                if line.startswith("d"):
                    continue
                a=list(map(int,line.split()))
                assert a.pop()==0
                ok,_=ck.propagate(assumptions=[-x for x in a])
                assert not ok or ck.get_status() is False
                ck.add_clause(a)
                digest.update((" ".join(map(str,a+[0]))+"\n").encode())
                checks+=1
        done.append((T,H))
print("supplement UNSAT",len(done),"labeled",sum(orb[p] for p in done),
      "RUP incl final",checks,"sha256",digest.hexdigest(),
      "combined orbits",177+len(done),"combined labeled",1607+sum(orb[p] for p in done),
      "combined RUP",1566211+checks,"unfinished",set(remaining)-set(done),
      "seconds",round(monotonic()-start,1),flush=True)
```
