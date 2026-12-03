```python
import itertools as it
from collections import Counter, defaultdict
from functools import cache
import networkx as nx

# Close the block-contact pattern into a ring. Each block now uses TWO
# marked heptagons, not necessarily cofacial with each other. In particular
# h=2 identifies two separate interfaces between the same two blocks.
def blocks():
    g = nx.cycle_graph(5)
    for t,a in enumerate((0,2,5,8),1):
        x,y = g[a]
        b = len(g)
        g.remove_node(a)
        nx.add_path(g,(a,b,b+1,b+2))
        g.add_edges_from(it.product((x,y),(a,b+2)))
        def pent(p):
            if len(p)==5:
                if p[1]<p[-1] and p[0] in g[p[-1]]:
                    yield p
            else:
                for v in g[p[-1]]:
                    if v>p[0] and v not in p:
                        yield from pent(p+(v,))
        faces = [f for u in g for f in pent((u,))]
        es = [frozenset(tuple(sorted((v,f[i-1]))) for i,v in enumerate(f)) for f in faces]
        H = set()
        def visit(s):
            miss = next((p for p in es if p.isdisjoint(s)), None)
            if miss is None:
                assert len(s)==t+1
                H.add(tuple(sorted(s)))
            elif len(s)<=t:
                for e in miss:
                    visit(s|{e})
        visit(set())
        for F in sorted(H):
            h = g.copy()
            add = {}
            for u,v in F:
                x = len(h)
                h.remove_edge(u,v)
                nx.add_path(h,(u,x,x+1,v))
                add[u,v],add[v,u]=(x,x+1),(x+1,x)
            fs=[tuple(w for i,v in enumerate(f) for w in (v,)+add.get((v,f[(i+1)%5]),()))
                for f in faces]
            adj=[sum(1<<j for j in h[i]) for i in range(len(h))]
            @cache
            def alpha(s):
                if not s:
                    return 0
                x=s&-s
                r=s^x
                return max(alpha(r),1+alpha(r&~adj[x.bit_length()-1]))
            def gen(s,m):
                if not s:
                    yield m
                    return
                x=s&-s
                r=s^x
                q=r&~adj[x.bit_length()-1]
                if alpha(r)==alpha(s):
                    yield from gen(r,m)
                if 1+alpha(q)==alpha(s):
                    yield from gen(q,m|x)
            n=(1<<len(h))-1
            assert 2*len(h)-5*alpha(n)==-1
            ms=list(gen(n,0))
            alpha.cache_clear()
            vm=[sum(1<<i for i,m in enumerate(ms) if m>>v&1) for v in range(len(h))]
            trip=[[vm[f[j]] & vm[f[(j+2)%7]] & vm[f[(j+4)%7]]
                   for j in range(7)] for f in fs]
            assert all(all(row) for row in trip)
            yield t,F,fs,trip

D=[tuple((a+s*x)%7 for x in range(7)) for s in (1,-1) for a in range(7)]
pm=[[sum(((m>>v)&1)<<i for i,v in enumerate(p)) for m in range(128)] for p in D]
FULL=(1<<49)-1
def rows(m):
    return [(m>>(7*i))&127 for i in range(7)]
def orbit(m):
    a=rows(m)
    out=set()
    for permcol in pm:
        v=[permcol[x] for x in a]
        for permrow in D:
            out.add(sum(v[j]<<(7*i) for i,j in enumerate(permrow)))
    return out
def transpose(m):
    return sum(((m>>(7*i+j))&1)<<(7*j+i) for i in range(7) for j in range(7))
def comp(a,b):
    v=rows(b)
    union=[0]*128
    for i,x in enumerate(v):
        k=1<<i
        union[k:2*k]=[s|x for s in union[:k]]
    return sum(union[x]<<(7*i) for i,x in enumerate(rows(a)))

raw=defaultdict(set)
count=Counter()
representative={}
for t,F,fs,tr in blocks():
    for i,j in it.permutations(range(len(fs)),2):
        overlap=len(set(fs[i]) & set(fs[j]))
        m=sum(bool(x&y)<<(7*u+v) for u,x in enumerate(tr[i]) for v,y in enumerate(tr[j]))
        raw[overlap].add(m)
        count[overlap]+=1
        representative.setdefault(m,(t,F,fs[i],fs[j]))
print("ordered distinct marked faces, by # common vertices:",dict(sorted(count.items())),flush=True)

canon={}
orbs={}
def key(m):
    if m not in canon:
        orb=orbit(m)
        k=min(orb)
        orbs[k]=orb
        canon.update(dict.fromkeys(orb,k))
    return canon[m]

for d,rs in sorted(raw.items()):
    print("overlap, distinct raw transfer matrices, D7xD7 classes, minimum supported "
          "pairs, minimum row size:",
          d,len(rs),len({key(m) for m in rs}),min(m.bit_count() for m in rs),
          min(x.bit_count() for m in rs for x in rows(m)),flush=True)

def antichain(keys):
    keep=[]
    allkeep=[]
    for k in sorted(keys,key=int.bit_count):
        if not any((m&k)==m for m in allkeep):
            keep.append(k)
            allkeep.extend(orbs[k])
    return keep,allkeep

for bound in sorted(raw):
    keys={key(m) for d,rs in raw.items() if d<=bound for m in rs}
    ks,os=antichain(keys)
    print("at most this much intra-block rim overlap, minimal classes, oriented minima:",
          bound,len(ks),len(os),flush=True)
    if len(ks)*len(os)>250000:
        print("product enumeration skipped for this bound",flush=True)
        continue
    # The outer coordinate frames are free, so fix the first primitive
    # up to both symmetries; the second must still run over all orientations.
    par={key(comp(a,b)) for a in ks for b in os}
    ks2,os2=antichain(par)
    def ringmin(A,B):
        return min((a&b).bit_count() for a in A for b in B)
    # Reversing ordered ports transposes a transfer; this is also true for
    # a two-block path. Thus nonempty intersection equals ring feasibility.
    assert {key(transpose(a)) for a in ks}==set(ks)
    assert {key(transpose(a)) for a in ks2}==set(ks2)
    if max(len(ks2)*len(os2),len(ks)*len(os2))>3000000:
        print("large half library; retained only exact pair result:",ringmin(ks,os),flush=True)
        continue
    val=(ringmin(ks,os),ringmin(ks,os2),ringmin(ks2,os2))
    print("bound, two-block-path minimal classes/orientations, minimum jointly "
          "extendable signature pairs for rings of h=2,3,4:",
          bound,(len(ks2),len(os2)),val,flush=True)
    if not all(val):
        print("zero here obstructs only the all-triples sufficient condition; "
              "injections, odd girth, planarity and unrestricted maxima not yet checked",
              flush=True)
        break
```
