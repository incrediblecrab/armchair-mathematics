```python
from itertools import permutations, combinations
from collections import Counter, defaultdict
from functools import lru_cache
import hashlib
import networkx as nx

# Solve a bounded subsystem by constructing actual sets, rather than
# independent integer vectors. The target U consists of *all* odd g moving
# at most two of the twelve outside labels. This contains the entire
# four-parent saturation of the fifth-marker rows of orbit size <= 11.
I = bytes(range(16))
out = tuple(range(4,16))
edges = list(combinations(out,2))
T = list(combinations(range(16),2))
W = [(0,)+s for s in permutations((1,2,3))]

def cyc(*ww):
    g = bytearray(I)
    for w in ww:
        for i,j in zip(w,w[1:]+w[:1]): g[i]=j
    return bytes(g)

def swap(g,i,j):
    h = bytearray(g)
    h[i],h[j]=h[j],h[i]
    return bytes(h)

def after(g,i,p):
    h = bytearray(g)
    h[i],h[p]=p,h[i]
    return bytes(h)

def odd(s):
    return sum(a>b for a,b in combinations(s,2))%2

def outside(g):
    return tuple(i for i in out if g[i]!=i)

def unbracket(g):
    # Delete the outside symbols from cycles, retaining the four-mark permutation.
    h = bytearray(I)
    for i in range(4):
        j=g[i]
        while j>=4: j=g[j]
        h[i]=j
    return bytes(h)

bases = [bytes(s)+I[4:] for s in permutations(range(4)) if not odd(s)]
rows = set()
for k in range(3):
    for A in combinations(out,k):
        labels = (0,1,2,3)+A
        for s in permutations(labels):
            if not odd(s) or any(x==y for x,y in zip(A,s[4:])): continue
            g=bytearray(I)
            for i,j in zip(labels,s): g[i]=j
            rows.add(bytes(g))
S = {h:{after(h,i,p):(i,p) for i in range(4) for p in out} for h in bases}
B = {h:{swap(h,*e):e for e in edges} for h in bases}
generic = sorted(r for r in rows if len(outside(r))==2 and
                 r[r[outside(r)[0]]] != outside(r)[0])
# An outside point in a mixed 2-cycle is not a pure exterior transposition.
generic = sorted(r for r in rows if len(outside(r))==2 and
                 not all(r[i] in outside(r) for i in outside(r)))
target0 = {r for r in rows if not outside(r)}
assert rows == target0 | set(generic) | set().union(*S.values(),*B.values())

def trace(g):
    a=outside(g)
    if len(a)<=2: pairs=T
    elif len(a)<=4:
        # Reducing support must fix an outside point i; the transposition
        # of input positions is then uniquely {i,g^{-1}(i)}.
        pairs={tuple(sorted((i,g.index(i)))) for i in a}
    else: return []
    return [r for i,j in pairs if (r:=swap(g,i,j)) in rows]

def centers(spec):
    result=[I]
    for w,v in zip(W,spec):
        h=cyc(w)
        result.append(swap(h,*v) if len(v)==2 and v[0]>=4 else after(h,*v))
    return result

def solve(spec):
    chosen=set()
    covered=set()
    counts=Counter()
    def take(g,role):
        hits=trace(g)
        assert hits and not covered.intersection(hits) and g not in chosen
        chosen.add(g)
        covered.update(hits)
        counts[role]+=1
    for g in centers(spec): take(g,"seed")
    assert target0<=covered
    for h in bases:
        ss=set(S[h])-covered
        bb=set(B[h])-covered
        if (len(ss)+len(bb))%2:
            # A consecutive pair inserted after i has three special neighbors:
            # the two one-point insertions and h times the exterior swap.
            done=False
            for i in range(4):
                if done: break
                for p,q in permutations(out,2):
                    g=after(after(h,i,p),p,q)
                    tr=set(trace(g))
                    if len(tr&ss)==2 and len(tr&bb)==1 and tr.isdisjoint(covered):
                        take(g,"triple")
                        ss-=covered
                        bb-=covered
                        done=True
                        break
            assert done,("no parity repair",spec,h)
        # Match one-point insertions to exterior edges, then any leftover
        # disjoint exterior edges together. Each center covers exactly its
        # two endpoints in U, not just in this matching graph.
        gr=nx.Graph()
        gr.add_nodes_from(sorted(ss|bb))
        for a in sorted(ss):
            p=S[h][a][1]
            for b in sorted(bb):
                if p not in B[h][b]: gr.add_edge(a,b)
        for a,b in combinations(sorted(bb),2):
            if set(B[h][a]).isdisjoint(B[h][b]): gr.add_edge(a,b)
        mm=nx.max_weight_matching(gr,maxcardinality=True)
        assert len(mm)*2==len(ss)+len(bb),("matching deficiency",spec,h)
        for a,b in mm:
            if b in ss: a,b=b,a
            g=swap(a,*B[h][b])
            assert set(trace(g))=={a,b}
            take(g,"pair")
    assert rows-covered<=set(generic)
    for g in generic:
        if g in covered: continue
        e=next(e for e in edges if all(g[i]==i for i in e))
        x=swap(g,*e)
        assert trace(x)==[g]
        take(x,"private")
    assert covered==rows
    tally=Counter(r for g in chosen for r in trace(g))
    assert set(tally)==rows and set(tally.values())=={1}
    assert all(g==I or sum(g[i]!=i for i in range(16))>4 for g in chosen)
    digest=hashlib.sha256(b''.join(sorted(chosen))).hexdigest()
    return len(chosen),dict(counts),digest

print("odd target counts by moved outside labels:",
      sorted(Counter(len(outside(r)) for r in rows).items()),flush=True)
for s in range(7):
    spec=[(0,4+i) if i<s else (4+s+2*(i-s),5+s+2*(i-s)) for i in range(6)]
    print("disjoint supports; singleton rows",s,"size, construction counts, SHA256:",
          solve(spec),flush=True)

# Also test highly overlapping candidates in each pure branch.
spec=[(4,5+i) for i in range(6)]
print("six-edge star:",solve(spec),flush=True)
from itertools import product
for idx in combinations(range(6),4):
    found=False
    for aa in product(range(4),repeat=4):
        spec=[(0,5+i) for i in range(6)]
        for i,a in zip(idx,aa): spec[i]=(a,4)
        cc=centers(spec)
        if any(sum(x!=y for x,y in zip(g,h))<=4 for g,h in combinations(cc,2)): continue
        found=True
        break
    if found:
        print("four singletons share one label:",spec,solve(spec),flush=True)
        break
else:
    raise AssertionError("missing compatible 4-block")
```
