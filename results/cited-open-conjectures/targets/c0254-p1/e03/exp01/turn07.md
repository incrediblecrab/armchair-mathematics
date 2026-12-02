```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from time import monotonic
import networkx as nx
import numpy as np

# Meet in the middle on edge decorations, not vertex colorings. This permits
# testing all 4^16 decorations of the edge-rooted Petersen kernel. Besides a
# bare edge and an A/B site, c is the actual two-junction segment [e;a|a;e].
def symmetric(x, y):
    flip = lambda q: tuple((a,b,-z) for a,b,z in q)
    return (tuple(x),tuple(y),flip(y),flip(x))

T = (
    symmetric([(1,1,0)], [(0,0,0)]),
    symmetric([(0,0,0)], [(0,1,0),(1,0,0)]),
    symmetric([(0,0,0),(0,0,1)], [(0,1,1),(1,0,-1)]),
    symmetric([(0,0,1),(1,1,-1)], [(0,0,0),(0,1,1),(1,0,-1)]),
)
names = ".ABc"

def partition(edges, root):
    m = len(edges)
    n = m//2
    best = None
    for ix in combinations(range(m), n):
        if m==2*n and ix[0]!=0:
            continue
        ii = set(ix)
        p = [e for k,e in enumerate(edges) if k in ii]
        q = [e for k,e in enumerate(edges) if k not in ii]
        pv = {v for e in p for v in e}
        qv = {v for e in q for v in e}
        bag = (pv & qv) | {root}
        key = (len(bag),max(len(pv),len(qv)),abs(len(pv)-len(qv)))
        if best is None or key<best[0]:
            best = key,p,q,bag
    return best[1:]

# Exact half-table indexed by (boundary colors, boundary used incidences,
# number of owned black cubic vertices + sum of internal half-imbalances).
# Vertex colors may be forgotten after enumeration, but used boundary
# incidences must be kept for joining the halves.
def half(es, root, bag, owned):
    V = sorted({v for e in es for v in e} - {root})
    rm = 1<<root
    bm = sum(1<<v for v in bag)
    om = sum(1<<v for v in owned)
    keep = [bm]*(len(es)+1)
    for k in reversed(range(len(es))):
        u,v = es[k]
        keep[k] = keep[k+1] | (1<<u) | (1<<v)
    ext = []
    for u,v in es:
        ext.append([[[((a<<u)|(b<<v),z) for a,b,z in tab[t]] for tab in T]
                    for t in range(4)])
    out = defaultdict(int)
    for mask in range(1<<len(V)):
        x = rm | sum(1<<v for j,v in enumerate(V) if mask>>j&1)
        dp = {(0,(x&om).bit_count()):1}
        for k,(u,v) in enumerate(es):
            opts = ext[k][2*((x>>u)&1)+((x>>v)&1)]
            stride = 4**k
            nd = {}
            for (use,z),bits in dp.items():
                for digit,ch in enumerate(opts):
                    shifted = bits << (digit*stride)
                    for need,j in ch:
                        if not need&use:
                            key = ((need|use)&keep[k+1],z+j)
                            nd[key] = nd.get(key,0) | shifted
            dp = nd
        for (u,z),bits in dp.items():
            out[x&bm,u,z] |= bits
    return dict(out)

# A success rectangle L x R consists entirely of compatible layouts. For
# each exact left state, union ALL right states giving the desired witness.
def rectangles(H,K,bag,root,n,mode):
    bm = sum(1<<v for v in bag)
    rm = 1<<root
    grouped = defaultdict(int)
    for (col,use,z),left in H.items():
        right = 0
        sub = bm ^ use
        v = sub
        while True:
            if "S" in mode:
                right |= K.get((col,v,n//2-z),0)
            if "F" in mode and not ((v|use)&rm):
                right |= K.get((col,v,n//2-1-z),0)
            if not v:
                break
            v = (v-1)&sub
        if right:
            grouped[right] |= left
    rev = defaultdict(int)
    for r,l in grouped.items():
        rev[l] |= r
    return sorted(rev.items(),key=lambda p:p[0].bit_count()*p[1].bit_count(),reverse=True)

def transpose(masks, count):
    # For each layout return a bitset of its incident witness rectangles.
    w = (len(masks)+7)//8
    if not w:
        return [0]*count
    out = np.zeros((count,w),dtype=np.uint8)
    size = (count+7)//8
    for start in range(0,len(masks),64):
        block = masks[start:start+64]
        raw = b"".join(v.to_bytes(size,"little") for v in block)
        arr = np.frombuffer(raw,dtype=np.uint8).reshape(len(block),size)
        bit = np.unpackbits(arr,axis=1,bitorder="little")[:,:count]
        out[:,start//8:(start+len(block)+7)//8] = np.packbits(
            bit.T,axis=1,bitorder="little")
    return [int.from_bytes(row,"little") for row in out]

# Count exactly the pairs outside the union of rectangles. At a tree node
# the AND of its rows gives witnesses valid for EVERY left layout beneath
# it. Remove their covered right columns. For few residual columns use
# the identical computation transposed; no sampling or timeout verdict.
def missing(rect, nl, nr, limit=512):
    L = [l for l,r in rect]
    R = [r for l,r in rect]
    left = transpose(L,nl)
    right = transpose(R,nr)
    levels = [left]
    while len(levels[-1])>1:
        row = levels[-1]
        levels.append([row[k]&row[k+1] for k in range(0,len(row),2)])
    allL,allR = (1<<nl)-1,(1<<nr)-1
    noL,noR = [allL^v for v in L],[allR^v for v in R]
    def exclude(rem,common,complements):
        while rem and common:
            b = common&-common
            rem &= complements[b.bit_length()-1]
            common ^= b
        return rem
    @lru_cache(maxsize=2048)
    def holes_at_column(j):
        return exclude(allL,right[j],noL)
    count = 0
    examples = []
    visits = 0
    def visit(h,i,last,rem):
        nonlocal count,visits
        visits += 1
        common = levels[h][i]
        rem = exclude(rem,common^last,noR)
        if not rem:
            return
        if h==0:
            count += rem.bit_count()
            while rem and len(examples)<limit:
                b = rem&-rem
                examples.append((i,b.bit_length()-1))
                rem ^= b
            return
        if h>=3 and rem.bit_count()<=6:
            width = 1<<h
            start = i*width
            keep = (1<<width)-1
            while rem:
                b = rem&-rem
                rem ^= b
                j = b.bit_length()-1
                holes = (holes_at_column(j)>>start)&keep
                count += holes.bit_count()
                while holes and len(examples)<limit:
                    a = holes&-holes
                    examples.append((start+a.bit_length()-1,j))
                    holes ^= a
            return
        visit(h-1,2*i,common,rem)
        visit(h-1,2*i+1,common,rem)
    visit(len(levels)-1,0,0,allR)
    return count,examples,visits

def signature(H,K,i,j,root,n):
    lbit,rbit = 1<<i,1<<j
    right = defaultdict(list)
    for (col,v,z),bs in K.items():
        if bs&rbit:
            right[col].append((v,z))
    S,F = set(),set()
    for (col,u,x),bs in H.items():
        if bs&lbit:
            for v,y in right[col]:
                if not u&v:
                    d = 1+2*(x+y-n//2)
                    S.add(d)
                    if not (u|v)&(1<<root):
                        F.add(d)
    return tuple(sorted(S)),tuple(sorted(F))

def analyze(label,g,e,small_check=None):
    start = monotonic()
    n = len(g)
    edges = [tuple(sorted(f)) for f in g.edges() if set(f)!=set(e)]
    edges += [(e[0],n),(e[1],n)]
    p,q,bag = partition(edges,n)
    pv = {v for f in p for v in f}-{n}
    H = half(p,n,bag,pv)
    K = half(q,n,bag,set(range(n))-pv)
    nl,nr = 4**len(p),4**len(q)
    print(label,"layouts",nl*nr,"split",len(p),len(q),"boundary",sorted(bag),
          "half-states",len(H),len(K),"preparation seconds",round(monotonic()-start,2),flush=True)
    results = {}
    for mode in (("S","F","SF") if small_check else ("S",)):
        rect = rectangles(H,K,bag,n,n,mode)
        count,ex,vis = missing(rect,nl,nr)
        results[mode] = count
        print(label,"missing",mode,count,"rectangles",len(rect),"tree visits",vis,
              "seconds",round(monotonic()-start,2),flush=True)
        if mode!="S":
            continue
        if len(ex)==count:
            hist = Counter()
            bad = []
            for i,j in ex:
                s,f = signature(H,K,i,j,n,n)
                assert 1 not in s
                hist[s,f] += 1
                if -1 not in f:
                    bad.append((i,j,s,f))
            print(label,"all signatures lacking 1 in S:",dict(hist),
                  "P failures:",len(bad),flush=True)
            for i,j,s,f in bad[:12]:
                words = "".join(names[(v//4**k)%4]
                                for v,es in [(i,p),(j,q)] for k in range(len(es)))
                print("P FAILURE: root",n,"edges",p+q,"decorations",words,"S,F",s,f,flush=True)
        elif not small_check:
            rect = rectangles(H,K,bag,n,n,"SF")
            num,ex2,vis = missing(rect,nl,nr)
            print(label,"P failures",num,"rectangle-tree visits",vis,flush=True)
            for i,j in ex2[:12]:
                words = "".join(names[(v//4**k)%4]
                                for v,es in [(i,p),(j,q)] for k in range(len(es)))
                print("P FAILURE: root",n,"edges",p+q,"decorations",words,
                      "S,F",signature(H,K,i,j,n,n),flush=True)
    if small_check:
        assert [results[k] for k in ("S","F","SF")]==small_check

analyze("K4 control",nx.complete_graph(4),(0,1),[3,55,0])
analyze("prism rung control",nx.circular_ladder_graph(3),(0,3),[1,79,0])
analyze("Petersen",nx.petersen_graph(),(0,1))
```
