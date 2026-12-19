```python
from itertools import combinations, permutations, product
from time import monotonic
import numpy as np

# All nearest-column offsets, including independent -1 and +1 choices.
# Reversing the column coordinate exchanges the first-heavy offsets +1 and -1.
H = [(0,3),(1,3),(1,4),(2,4),(2,5)]
start_time = monotonic()

def verify(L,T):
    n = 6*L
    V = range(n)
    E = {(6*i+u,6*i+v) for i in range(L) for u,v in permutations(range(6),2)
         if u//3 == v//3}
    E.update((6*i+u,6*((i+d)%L)+v) for u,v,d in T for i in range(L))
    out = [set() for _ in V]
    inc = [set() for _ in V]
    for x,y in E:
        out[x].add(y)
        inc[y].add(x)
    Slist = [s for h in range(3) for s in combinations(V,h)]
    def reach(adj,x,S,ban=None):
        seen,stack = {x},[x]
        while stack:
            a = stack.pop()
            for b in adj[a]:
                if b not in S and b not in seen and (a,b) != ban:
                    seen.add(b)
                    stack.append(b)
        return seen
    for S in Slist:
        x = next(x for x in V if x not in S)
        assert all(len(reach(adj,x,S)) == n-len(S) for adj in (out,inc))
    assert all(min(len(out[x]),len(inc[x])) == 3 < max(len(out[x]),len(inc[x])) for x in V)
    heavy = {(x,y) for x,y in E if len(out[x]) > 3 and len(inc[y]) > 3}
    assert heavy == {(6*i+u,6*((i+d)%L)+v) for u,v,d in T[:5] for i in range(L)}
    cert = []
    for u,v,d in T[:5]:
        y = 6*(d%L)+v
        S = next(S for S in Slist if u not in S and y not in S and
                 y not in reach(out,u,S,(u,y)))
        cert.append(((u,y),S,sorted(reach(out,u,S,(u,y)))))
    print("VERIFIED",L,T,"intact checks",len(Slist),"heavy representatives",cert,flush=True)

def sweep(first):
    templates = []
    for r,c in product(range(3),range(3,6)):
        for p in permutations([x for x in range(3) if x != r]):
            Q = list(zip([x for x in range(3,6) if x != c],p))
            pairs = H + [(0,r),(c,5)] + Q
            for ds in product((-1,0,1),repeat=6):
                for dr,dc in product((-1,1),repeat=2):
                    shifts = (first,)+ds[:4]+(dr,dc)+ds[4:]
                    templates.append([(*pair,d) for pair,d in zip(pairs,shifts)])
    T = np.array(templates,dtype=np.int8)
    del templates
    K = len(T)
    U = (1<<K)-1
    mask = [[] for _ in range(9)]
    for t,col in enumerate(T.transpose(1,0,2)):
        for entry in np.unique(col,axis=0):
            u,v,d = map(int,entry)
            m = np.packbits((col == entry).all(axis=1),bitorder="little")
            mask[t].append((1<<u,1<<v,d,int.from_bytes(m.tobytes(),"little")))

    # A state gives the sides of the two triangles and the deleted rows.
    # Up to two deletions always leave both triangles nonempty and connected.
    states = []
    for h in range(3):
        for S in combinations(range(6),h):
            alive = 63 ^ sum(1<<x for x in S)
            for color in range(4):
                left = alive & ((7 if color&1 else 0)|(56 if color&2 else 0))
                states.append((h,color,left,alive^left))
    nodes = [(s,k) for s,(h,*_) in enumerate(states) for k in range(h,3)]
    ID = {a:i for i,a in enumerate(nodes)}
    trans = [[] for _ in nodes]
    for s,(h,c,left,right) in enumerate(states):
        for b,(hh,cc,ll,rr) in enumerate(states):
            if h+hh > 2:
                continue
            crosses = []
            seen = twice = 0
            for choices in mask:
                m = 0
                for u,v,d,bits in choices:
                    src = ll if d == -1 else left
                    dst = rr if d == 1 else right
                    if u & src and v & dst:
                        m |= bits
                crosses.append(m)
                twice |= seen & m
                seen |= m
            zero = U ^ seen
            only = [(j+2,m & ~twice) for j,m in enumerate(crosses[:5]) if m & ~twice]
            if zero or only:
                for k in range(h,3-hh):
                    trans[ID[s,k]].append((ID[b,k+hh],cc,zero,only))

    # Each entry has seven bitsets: no crossing, nontrivial no crossing,
    # and precisely one crossing of each of the five possible heavy types.
    # Start and end at the same clean column. Every ring of length >=3
    # has a clean column, so this loses no cut and no marked-arc witness.
    def blank():
        return [[0]*7 for _ in nodes]
    F = [blank() for _ in range(4)]
    for c in range(4):
        row = F[c][ID[c,0]]
        row[0] = U
        if c in (1,2):
            row[1] = U
    history = [F]
    last_summary = None
    for L in range(1,65):
        G = [blank() for _ in range(4)]
        for root,(f,g) in enumerate(zip(F,G)):
            for row,edges in zip(f,trans):
                if not any(row):
                    continue
                z = row[0]
                marked = [(j,row[j]) for j in range(2,7) if row[j]]
                for i,c,ok,only in edges:
                    dst = g[i]
                    if ok:
                        nz = z & ok
                        dst[0] |= nz
                        dst[1] |= nz if root in (1,2) or c != root else row[1] & ok
                        for j,old in marked:
                            dst[j] |= old & ok
                    if z:
                        for j,one in only:
                            dst[j] |= z & one
        if L >= 3:
            ans = [0]*7
            for c,g in enumerate(G):
                for k in range(3):
                    a = g[ID[c,k]]
                    for j in range(1,7):
                        ans[j] |= a[j]
            strong = U ^ ans[1]
            bins = [U]
            for m in ans[2:]:
                nxt = [0]*(len(bins)+1)
                for i,v in enumerate(bins):
                    nxt[i] |= v & ~m
                    nxt[i+1] |= v & m
                bins = nxt
            summary = tuple(tuple((v & side).bit_count() for v in bins)
                            for side in (U^strong,strong))
            if summary != last_summary:
                print("first offset",first,"L",L,"counts for scores 0..5",
                      "not intact / intact",summary,flush=True)
            if L == 3 and first == 0:
                assert summary == ((72,288,216,0,0,0),(48384,3456,72,0,0,0))
            last_summary = summary
            good = strong & bins[5]
            if good:
                i = (good & -good).bit_length()-1
                verify(L,[tuple(map(int,q)) for q in T[i]])
                return True
            for period,prev in enumerate(reversed(history),1):
                if G == prev:
                    print("EXACT transfer-vector repetition: first offset",first,
                          "length",L,"equals",L-period,"period",period,
                          "therefore no later new outcome",flush=True)
                    return False
        F = G
        history = (history+[G])[-3:]
        if monotonic()-start_time > 245:
            print("time guard: completed through",L,"first offset",first,flush=True)
            return False
    print("completed through 64 without a proved period, first offset",first,flush=True)
    return False

for first in (0,1):
    if sweep(first) or monotonic()-start_time > 245:
        break
```
