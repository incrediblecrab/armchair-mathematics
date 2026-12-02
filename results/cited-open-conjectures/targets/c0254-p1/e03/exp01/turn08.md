```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from time import monotonic
import networkx as nx
import numpy as np

def symmetric(x,y):
    flip = lambda q: tuple((a,b,-z) for a,b,z in q)
    return (tuple(x),tuple(y),flip(y),flip(x))

T = (
    symmetric([(1,1,0)], [(0,0,0)]),
    symmetric([(0,0,0)], [(0,1,0),(1,0,0)]),
    symmetric([(0,0,0),(0,0,1)], [(0,1,1),(1,0,-1)]),
    symmetric([(0,0,1),(1,1,-1)], [(0,0,0),(0,1,1),(1,0,-1)]),
)
names = ".ABc"

# Open a distinguished kernel edge, keeping distinct terminals. Try to
# certify an operator that can be nested arbitrarily, not just single cores.
def split(g,e):
    n = len(g)
    mid = [tuple(sorted(f)) for f in g.edges() if set(f)!=set(e)]
    best = None
    for ix in combinations(range(len(mid)),len(mid)//2):
        inc = set(ix)
        p = [(n,e[0])]+[f for k,f in enumerate(mid) if k in inc]
        q = [(n+1,e[1])]+[f for k,f in enumerate(mid) if k not in inc]
        pv = {v for f in p for v in f if v<n}
        qv = {v for f in q for v in f if v<n}
        bag = pv&qv
        key = (len(bag),max(len(pv),len(qv)))
        if best is None or key<best[0]:
            best = key,p,q,bag,pv
    return best[1:]

def half(es,terminal,c,bag,owned):
    bm = sum(1<<v for v in bag)
    tm = 1<<terminal
    om = sum(1<<v for v in owned)
    V = sorted({v for f in es for v in f}-{terminal})
    keep = [bm|tm]*(len(es)+1)
    trans = {}
    for k in reversed(range(len(es))):
        u,v = es[k]
        keep[k] = keep[k+1]|(1<<u)|(1<<v)
        for i in range(4):
            trans[k,i] = [[((a<<u)|(b<<v),z) for a,b,z in t[i]] for t in T]
    out = defaultdict(int)
    for mask in range(1<<len(V)):
        x = (c<<terminal)|sum(1<<v for j,v in enumerate(V) if mask>>j&1)
        dp = {(0,(x&om).bit_count()):1}
        for k,(u,v) in enumerate(es):
            tabs = trans[k,2*((x>>u)&1)+((x>>v)&1)]
            nxt = {}
            for (use,z),bits in dp.items():
                for d,ch in enumerate(tabs):
                    shifted = bits<<(d*4**k)
                    for need,j in ch:
                        if not need&use:
                            key = (keep[k+1]&(use|need),z+j)
                            nxt[key] = nxt.get(key,0)|shifted
            dp = nxt
        for (u,z),bits in dp.items():
            out[x&bm,u&bm,z,int(bool(u&tm))] |= bits
    return dict(out)

def rectangles(H,K,bm,a,b,target):
    @lru_cache(None)
    def compatible(col,allowed,z):
        ans = 0
        sub = allowed
        while True:
            ans |= K.get((col,sub,z,0),0)
            if b:
                ans |= K.get((col,sub,z,1),0)
            if not sub:
                return ans
            sub = (sub-1)&allowed
    group = defaultdict(int)
    for (col,u,z,t),left in H.items():
        if t<=a:
            right = compatible(col,bm^u,target-z)
            if right:
                group[right] |= left
    rev = defaultdict(int)
    for r,l in group.items():
        rev[l] |= r
    return sorted(rev.items(),key=lambda lr:lr[0].bit_count()*lr[1].bit_count(),reverse=True)

def transpose(rows,n):
    size = (n+7)//8
    out = np.zeros((n,(len(rows)+7)//8),dtype=np.uint8)
    for k in range(0,len(rows),64):
        block = rows[k:k+64]
        arr = np.frombuffer(b"".join(v.to_bytes(size,"little") for v in block),
                            dtype=np.uint8).reshape(len(block),size)
        bit = np.unpackbits(arr,axis=1,bitorder="little")[:,:n]
        out[:,k//8:(k+len(block)+7)//8] = np.packbits(bit.T,axis=1,bitorder="little")
    return [int.from_bytes(row,"little") for row in out]

def missing(rect,nl,nr,limit=8192):
    ll,rr = [l for l,r in rect],[r for l,r in rect]
    rows = transpose(ll,nl)
    cols = transpose(rr,nr)
    levels = [rows]
    while len(levels[-1])>1:
        row = levels[-1]
        levels.append([row[k]&row[k+1] for k in range(0,len(row),2)])
    allL,allR = (1<<nl)-1,(1<<nr)-1
    noL,noR = [allL^v for v in ll],[allR^v for v in rr]
    def exclude(rem,common,comps):
        while rem and common:
            b = common&-common
            rem &= comps[b.bit_length()-1]
            common ^= b
        return rem
    @lru_cache(maxsize=2048)
    def column(j):
        return exclude(allL,cols[j],noL)
    count = 0
    holes = []
    def visit(h,i,last,rem):
        nonlocal count
        curr = levels[h][i]
        rem = exclude(rem,curr^last,noR)
        if not rem:
            return
        if not h:
            count += rem.bit_count()
            while rem and len(holes)<limit:
                b = rem&-rem
                holes.append((i,b.bit_length()-1))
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
                tmp = (column(j)>>start)&keep
                count += tmp.bit_count()
                while tmp and len(holes)<limit:
                    a = tmp&-tmp
                    holes.append((start+a.bit_length()-1,j))
                    tmp ^= a
            return
        visit(h-1,2*i,curr,rem)
        visit(h-1,2*i+1,curr,rem)
    visit(len(levels)-1,0,0,allR)
    return count,holes

def analyze(label,g,e,control=None):
    start = monotonic()
    n = len(g)
    p,q,bag,pv = split(g,e)
    H = half(p,n,0,bag,pv)
    K = [half(q,n+1,c,bag,set(range(n))-pv) for c in (0,1)]
    bm = sum(1<<v for v in bag)
    print(label,"layouts",4**(len(p)+len(q)),"split",[len(p),len(q)],
          "internal separator",sorted(bag),"half states",[len(h) for h in [H,*K]],flush=True)
    # A bare edge demands only these two endpoint states, up to color reversal.
    exc = set()
    for right in (0,1):
        a,b,z = T[0][right][0]
        rect = rectangles(H,K[right],bm,a,b,n//2+z)
        count,ex = missing(rect,4**len(p),4**len(q))
        print(label,"failed bare-edge query",(right,a,b,z),"layouts",count,
              "rectangles",len(rect),"elapsed",round(monotonic()-start,1),flush=True)
        if len(ex)!=count:
            print("exception list truncated: no aggregate cover conclusion",flush=True)
            return
        exc.update(ex)

    def decode(h,index):
        bit = 1<<index
        group = defaultdict(list)
        for (col,u,z,t),bits in h.items():
            if bits&bit:
                group[col].append((u,z,t))
        return group

    @lru_cache(maxsize=512)
    def left(i):
        return decode(H,i)

    @lru_cache(maxsize=512)
    def right(r,j):
        return decode(K[r],j)

    def openrows(i,j,r):
        states = set()
        for col,ls in left(i).items():
            for u,z,t in ls:
                for v,y,h in right(r,j).get(col,()):
                    if not u&v:
                        states.add((t,h,z+y-n//2))
        return tuple(sorted((a,b,z) for a,b,z in states if not any(
            (v,w,z) in states and (v,w)!=(a,b) for v in range(a+1) for w in range(b+1))))

    hist = Counter()
    new = Counter()
    exrep = {}
    for i,j in sorted(exc):
        tables = [openrows(i,j,r) for r in (0,1)]
        sims = "".join(name for name,t in zip(names,T) if all(
            any(v<=a and w<=b and y==z for v,w,y in tables[r])
            for r in (0,1) for a,b,z in t[r]))
        assert "." not in sims
        hist[sims] += 1
        if not sims:
            key = tuple(tables)
            new[key] += 1
            exrep.setdefault(key,(i,j))
    print(label,"not simulating bare edge",len(exc),
          "among those: other simulated representatives",dict(hist),
          "uncovered open types",len(new),"elapsed",round(monotonic()-start,1),flush=True)
    for key,cnt in new.most_common(6):
        i,j = exrep[key]
        word = "".join(names[(v//4**k)%4] for v,es in [(i,p),(j,q)] for k in range(len(es)))
        S = sorted({1-2*z for a,b,z in key[0] if a+b<=1})
        F = sorted({1-2*z for a,b,z in key[0] if a+b==0})
        print("NEW open type frequency",cnt,"example edges",p+q,"word",word,
              "tables 00,01",key,"root-closed S,F",S,F,flush=True)
    if control:
        assert (len(exc),sum(new.values()))==control

analyze("K4 control",nx.complete_graph(4),(0,1),(19,0))
analyze("Petersen",nx.petersen_graph(),(0,1))
```
