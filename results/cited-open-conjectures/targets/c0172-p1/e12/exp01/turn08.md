```python
from itertools import combinations, product
from functools import lru_cache, reduce
from operator import or_
from collections import Counter
import numpy as np
import networkx as nx

# Search for the strongest possible six-star conflict: all six choices of
# five stars extend the same word, but the six together do not. Count all
# surviving words as well; do not identify a failed word with a failed graph.
W = [w for w in product(range(4), repeat=6)
     if tuple(dict.fromkeys(w)) == tuple(range(len(set(w))))]
assert len(W) == 187
proper = np.array([all(x != y for x,y in zip(w,w[1:])) for w in W])
mult = np.array([(1,4,12,24,24)[len(set(w))] for w in W], np.int64)
path = {(i,i+1) for i in range(5)}
pc = np.array([x.bit_count() for x in range(16)],np.uint8)
ALL = np.full(len(W),2**64-1,np.uint64)
Z = np.zeros(len(W),np.uint64)

@lru_cache(None)
def triang(r):
    if len(r)<3:
        return ((),)
    return tuple(a+b+((r[0],r[j],r[-1]),) for j in range(1,len(r)-1)
                 for a in triang(r[:j+1]) for b in triang(r[j:]))

def half_catalog(n):
    r = tuple(range(n))
    yield from triang(r)
    p = n-1
    if p<6:
        return
    r = tuple(range(p))
    for k in range(3,p+1):
        for ring in combinations(r,k):
            pairs = tuple(zip(ring,ring[1:]+ring[:1]))
            fan = tuple((a,b,p) for a,b in pairs)
            pockets = [triang(tuple((a+i)%p for i in range((b-a)%p+1)))
                       for a,b in pairs]
            for pieces in product(*pockets):
                yield fan+sum(pieces,())

def data(f,offset):
    fs = tuple(tuple(x if x<6 else x+offset for x in t) for t in f)
    E = {tuple(sorted(e)) for t in fs for e in combinations(t,2)}
    assert path <= E
    N = [0]*9
    for u,v in E:
        N[u] |= 1<<v
        N[v] |= 1<<u
    chords = frozenset(e for e in E-path if e[1]<6)
    return fs,chords,N

# For nine bare vertices, a uint64 encodes exactly the 64 assignments of
# vertices 6,7,8 for one fixed path word, including all unused-color alignments.
C = np.empty((9,len(W),64),np.uint8)
for i in range(6):
    C[i] = (1<<np.array([w[i] for w in W],np.uint8))[:,None]
for j in range(3):
    C[j+6] = 1<<((np.arange(64,dtype=np.uint8)>>(2*j))&3)

@lru_cache(None)
def star(nb):
    mask = reduce(or_,(C[u] for u in range(9) if nb>>u&1))
    ok = pc[mask] >= min(3,nb.bit_count())
    return np.packbits(ok,axis=1,bitorder='little').view('<u8').ravel()

def allbutone(rows):
    pre = [ALL]
    for a in rows:
        pre.append(pre[-1]&a)
    end = ALL
    five = []
    for i in reversed(range(6)):
        five.append(pre[i]&end)
        end = end&rows[i]
    return pre[-1],five[::-1]

tot = Counter()
best = None
six_example = None
rare = None
for p,q in ((6,9),(7,8)):
    A = [data(f,0) for f in half_catalog(p)]
    B = [data(f,p-6) for f in half_catalog(q)]
    print("Half orders and catalogue sizes:",p,q,len(A),len(B),flush=True)
    for fa,ca,na in A:
        for fb,cb,nb in B:
            if ca&cb:
                tot['duplicate_chord'] += 1
                continue
            fs = fa+fb
            N = [u|v for u,v in zip(na,nb)]
            rows = [star(x) for x in N]
            joint,five = allbutone(rows[:6])
            tot['admissible_bare_pairs'] += 1
            # A guard incident with a path vertex makes a minimum
            # obstruction of size six impossible: normalizing that guard
            # to its face's missing color preserves every satisfied star
            # and satisfies that vertex. Thus for this diagnostic the only
            # relevant guardable triangle is (6,7,8), if it is facial.
            has_face = any(set(t)=={6,7,8} for t in fs)
            for guard in range(1+has_face):
                off = star(7<<6) if guard else rows[6]&rows[7]&rows[8]
                valid = (off&joint)!=0
                failed = (off!=0)&~valid
                can5 = np.array([(off&s)!=0 for s in five])
                num5 = can5.sum(axis=0)
                all6 = failed&(num5==6)
                cnt = int(valid.sum())
                tot['marked_gluings'] += 1
                tot['zero_gluings'] += int(not cnt)
                tot['without_proper_path_solution'] += int(not valid[proper].any())
                tot['common_but_failed_words'] += int(failed.sum())
                tot['six_way_words'] += int(all6.sum())
                tot['six_way_proper_words'] += int((all6&proper).sum())
                tot['gluings_with_six_way_word'] += int(all6.any())
                if failed.any():
                    h = max(np.flatnonzero(failed),
                            key=lambda k:(int(num5[k]),bool(proper[k])))
                    key = (int(num5[h]),bool(proper[h]),-cnt)
                    if best is None or key>best[0]:
                        best = (key,fa,fb,guard,int(h))
                if all6.any() and (six_example is None or cnt<six_example[0]):
                    h = int(np.flatnonzero(all6)[0])
                    six_example = cnt,fa,fb,guard,h
                if rare is None or cnt<rare[0]:
                    rare = cnt,fa,fb,guard
                if not cnt:
                    break
            if rare[0]==0:
                break
        if rare is not None and rare[0]==0:
            break
    print("Cumulative:",dict(tot),flush=True)
    if rare[0]==0:
        break

def independent(fa,fb,guard,h=None):
    fs = []
    for t in fa+fb:
        if guard and set(t)=={6,7,8}:
            fs.extend((a,b,9) for a,b in combinations(t,2))
        else:
            fs.append(t)
    inc = Counter(tuple(sorted(e)) for t in fs for e in combinations(t,2))
    g = nx.Graph(list(inc))
    rim = nx.Graph([e for e,k in inc.items() if k==1])
    assert len(set(map(frozenset,fs)))==len(fs) and set(inc.values())<={1,2}
    assert nx.is_connected(g) and nx.is_connected(rim) and all(d==2 for _,d in rim.degree())
    assert len(g)-len(inc)+len(fs)==1
    for v in g:
        link = nx.Graph([tuple(x for x in t if x!=v) for t in fs if v in t])
        assert nx.is_connected(link)
        assert sorted(d for _,d in link.degree()) == (
            [1,1]+[2]*(len(link)-2) if v in rim else [2]*len(link))
    # Direct enumeration with all guard colors and no color-symmetry quotient.
    n = len(g)
    total = 0
    words = set()
    hist = Counter()
    witness = None
    for lo in range(0,4**n,65536):
        ids = np.arange(lo,min(lo+65536,4**n),dtype=np.uint32)
        colors = [((ids>>(2*i))&3).astype(np.uint8) for i in range(n)]
        bit = [1<<x for x in colors]
        good = np.ones(len(ids),bool)
        mask = np.zeros(len(ids),np.uint8)
        for v in g:
            ok = pc[reduce(or_,(bit[u] for u in g[v]))] >= min(3,len(g[v]))
            if v<6:
                mask |= ok.astype(np.uint8)<<v
            else:
                good &= ok
        if h is not None:
            use = good.copy()
            for v,c in enumerate(W[h]):
                use &= colors[v]==c
            for s,k in enumerate(np.bincount(mask[use],minlength=64)):
                if k:
                    hist[s] += int(k)
        keep = good&(mask==63)
        total += int(keep.sum())
        words.update(map(int,np.unique(ids[keep]&4095)))
        if witness is None and keep.any():
            j = int(np.flatnonzero(keep)[0])
            witness = ''.join(str(x[j]) for x in colors)
    orbit_count = sum(sum(c<<(2*i) for i,c in enumerate(w)) in words for w in W)
    print("Independent certificate: half triangles",fa,fb,"guard678",guard,
          "outer",nx.cycle_basis(rim)[0],"bounded triangles",fs,
          "unrestricted valid maps",total,"path-word orbits",orbit_count,"witness",witness)
    if h is not None:
        print("Failed word",W[h],"exact pass-mask multiplicities",dict(sorted(hist.items())))
    return orbit_count

print("Narrowest graph:",rare[0],"surviving word orbits")
assert independent(*rare[1:])==rare[0]
if best is not None and rare[0]:
    key,fa,fb,guard,h = best
    print("Maximum number of feasible five-star subsets at a failed word:",
          key[0],"; proper path:",key[1])
    assert independent(fa,fb,guard,h)==-key[2]
```
