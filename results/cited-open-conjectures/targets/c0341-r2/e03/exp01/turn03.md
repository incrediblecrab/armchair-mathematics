```python
import itertools as it
import math, pickle
from collections import Counter
from functools import cache, reduce
from operator import and_, or_
import networkx as nx

with open("/tmp/chain-glue-w2s56_47.pickle", "rb") as f:
    blocks, universal = pickle.load(f)

P = [tuple((s+h*j) % 7 for j in range(7)) for h in (1,-1) for s in range(7)]
move = [[sum(((m >> v) & 1) << j for j,v in enumerate(p)) for m in range(128)]
        for p in P]
U = sum(1 << m for m in universal[7])

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def orient(r, p):
    return sum(1 << move[p][s] for s in bits(r))

def minimal(d):
    ans = {}
    for m in sorted(d, key=int.bit_count):
        if not any((old & m) == old for old in ans):
            ans[m] = d[m]
    return ans

# An interface is (left copy, left face, right copy, right face, dihedral map).
# Repeated choices of a central face are allowed: enforcing full agreement
# still suffices for leaves that in reality only use disjoint parts of it.
def verify(ids, joins):
    uf = nx.utils.UnionFind()
    for i,bi in enumerate(ids):
        for v in range(blocks[bi]["n"]):
            uf[i,v]
    for i,fi,j,fj,p in joins:
        a,b = blocks[ids[i]]["faces"][fi], blocks[ids[j]]["faces"][fj]
        for k in range(7):
            uf.union((i,a[k]), (j,b[P[p][k]]))
    cls = sorted(sorted(c) for c in uf.to_sets())
    mp = {x:k for k,c in enumerate(cls) for x in c}
    w = tuple(map(len,cls))
    g = nx.Graph()
    g.add_nodes_from(range(len(cls)))
    for i,bi in enumerate(ids):
        for u,v in blocks[bi]["edges"]:
            g.add_edge(mp[i,u],mp[i,v])
    if nx.number_of_selfloops(g):
        return "loop"
    if not nx.check_planarity(g)[0]:
        return "nonplanar"
    og = math.inf
    for v in g:
        dist = nx.single_source_shortest_path_length(g,v)
        og = min(og, min((dist[x]+dist[y]+1 for x,y in g.edges
                          if (dist[x]-dist[y])%2 == 0), default=math.inf))
    if og < 7:
        return "short odd cycle "+str(og)
    adj = [sum(1<<j for j in g[i]) for i in g]
    @cache
    def mw(s):
        if not s:
            return 0
        v = max(bits(s), key=lambda v:(s & adj[v]).bit_count())
        r = s ^ (1<<v)
        return max(mw(r), w[v]+mw(r & ~adj[v]))
    M = mw((1<<len(g))-1)
    W = sum(w)
    assert M < sum(blocks[i]["a"] for i in ids) and 2*W > 5*M
    print("CERTIFICATE: blocks (t,F), quotient edges, preimage weights, odd girth, W,M,2W-5M",
          [(blocks[i]["t"],blocks[i]["F"]) for i in ids], sorted(g.edges),
          w,og,W,M,2*W-5*M,flush=True)
    raise SystemExit

leaf = {}
for bi,b in enumerate(blocks):
    for fi,tab in enumerate(b["tabs"]):
        raw = sum(1<<m for m in tab)
        for p in range(14):
            leaf.setdefault(orient(raw,p), (bi,fi,p))
nleaf = 14*sum(len(b["faces"]) for b in blocks)
leafmin = minimal(leaf)
assert reduce(and_, leaf) == U
print("oriented exposable leaf choices, distinct relations, inclusion-minimal relations:",
      nleaf,len(leaf),len(leafmin),flush=True)

half = {}
halfcount = 0
starcount,starbad,alldisk = Counter(),Counter(),Counter()
badexamples = Counter()
for ci,b in enumerate(blocks):
    tabs = b["tabs"]
    allm = (1<<len(b["maxima"]))-1
    allowed = []
    cores = []
    for tab in tabs:
        d = {}
        for rel,rep in leafmin.items():
            mask = reduce(or_, (v for s,v in tab.items() if rel >> s & 1), 0)
            d.setdefault(mask,rep)
        d = minimal(d)
        allowed.append(d)
        cores.append(reduce(and_,d))
    alldisk[bool(reduce(and_,cores))] += 1
    for h in (2,3,4):
        for fs in it.combinations_with_replacement(range(len(tabs)), h-1):
            starcount[h] += 1
            if reduce(and_,(cores[f] for f in fs)):
                continue
            bad = next((ms for ms in it.product(*(allowed[f] for f in fs))
                        if not reduce(and_,ms)),None)
            if bad is not None:
                starbad[h] += 1
                if sum(badexamples.values()) < 50:
                    reps = [allowed[f][m] for f,m in zip(fs,bad)]
                    ids = [ci]+[bi for bi,_,_ in reps]
                    joins = [(0,f,i,fi,p) for i,(f,(_,fi,p)) in enumerate(zip(fs,reps),1)]
                    badexamples[verify(ids,joins)] += 1

    # Outgoing signatures of a two-block half. The *same* maximum of the
    # central block must match its leaf and realize its outgoing signature.
    for out,tab in enumerate(tabs):
        for att,d in enumerate(allowed):
            halfcount += nleaf
            for mask,rep in d.items():
                rel = sum(1<<s for s,v in tab.items() if v & mask)
                half.setdefault(rel,(ci,out,att,rep))

print("stars with any exposable faces (including repeated faces): h, "
      "root/multiset-of-faces, empty-match subsets, labeled leaf assignments",
      [(h,starcount[h],starbad[h],starcount[h]*nleaf**(h-1)) for h in (2,3,4)],
      flush=True)
print("central block admits one maximum compatible with EVERY possible leaf on EVERY face:",
      dict(alldisk),"first invalid witnesses, if any:",dict(badexamples),flush=True)
halfmin = minimal(half)
turned = {}
for r,desc in halfmin.items():
    for p in range(14):
        turned.setdefault(orient(r,p),(desc,p))
turned = minimal(turned)
print("two-block halves, retained raw relations, minimal raw / oriented, "
      "minimum number of universal triplets supported:",
      halfcount,len(half),len(halfmin),len(turned),
      min((r & U).bit_count() for r in turned),flush=True)

least = 128
empty = Counter()
for r,(c,o,a,lr) in halfmin.items():
    for s,((d,q,b,ls),p) in turned.items():
        least = min(least,(r&s).bit_count())
        if not r&s:
            i,j,pi = lr
            k,l,pk = ls
            empty[verify([c,i,d,k],[(0,a,1,j,pi),(0,o,2,q,p),(2,b,3,l,pk)])] += 1
print("ordered four-block paths, least number of jointly extendable middle signatures, "
      "incompatible minimal pairs:",14*halfcount**2,least,dict(empty))
```
