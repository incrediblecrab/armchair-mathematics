```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import product
from operator import or_

# Representatives of the joint inclusion-minimal alphabet from turn 3.
tiles = {
    "W":   "01 02 12",
    "N7":  "01 02 12 34 23 13 24",
    "N2":  "01 02 12 34 14 24",
    "P50": "01 02 03 12 13 14 15 23 24 25 45",
    "P31": "01 02 03 04 13 14 24 34",
    "P45": "01 02 03 04 13 23 24 34",
    "P66": "01 02 03 13 14 23 24 34",
    "P11": "01 02 03 04 05 13 14 24 25 34 45",
    "P59": "01 02 03 13 14 15 23 25 34 35 45",
    "P29": "01 02 03 04 13 14 15 24 25 34 45",
}
def records(text):
    E = [tuple(map(int,t)) for t in text.split()]
    n = 1 + max(map(max,E))
    N = [[a+b-v for a,b in E if v in (a,b)] for v in range(n)]
    R = set()
    for c in product(range(4),repeat=n-1):
        col = (0,)+c
        m = [reduce(or_,(1 << col[w] for w in ns),0) for ns in N]
        if all(m[v].bit_count() >= min(3,len(N[v])) for v in range(3,n)):
            R.add((col[1],col[2],m[1],m[2],m[0]))
    return R

sub = [[t for t in range(16) if (s&t)==t] for s in range(16)]
triples = (7,11,13,14)
diag = sum(1<<(65*i) for i in range(64))
mask64 = (1<<64)-1

@lru_cache(None)
def contribution(l,r,a,b):
    rows = sum(1<<(64*(16*l+i)) for i in range(16) if (i|a).bit_count()>=3)
    cols = sum(1<<(16*r+j) for j in sub[b])
    return rows*cols

def relation(R):
    exact = [0]*16
    for l,r,a,b,h in R:
        exact[h] |= contribution(l,r,a,b)
    return tuple(reduce(or_,(v for h,v in enumerate(exact) if h&s==s),0)
                 for s in range(15))

def below(A,B):
    return all(a&b==a for a,b in zip(A,B))

def minimal(pairs):
    kept = {}
    for A in sorted(pairs,key=lambda X:sum(x.bit_count() for x in X)):
        if not any(below(B,A) for B in kept):
            kept[A] = pairs[A]
    return kept

def multiplier(B):
    rows = [[(b>>(64*j))&mask64 for j in range(64)] for b in B]
    @lru_cache(maxsize=16384)
    def reach(s,m):
        if not m:
            return 0
        bit = m & -m
        return rows[s][bit.bit_length()-1] | reach(s,m^bit)
    def times(A):
        ar = [[(a>>(64*j))&mask64 for j in range(64)] for a in A]
        out = []
        for s in range(15):
            rr = [0]*64
            for t in sub[s]:
                for j,m in enumerate(ar[t]):
                    rr[j] |= reach(s^t,m)
            out.append(sum(v<<(64*j) for j,v in enumerate(rr)))
        return tuple(out)
    return times

def literal_accepts(word,R):
    # Independent reference: exact masks (no downward closure), exact hub union.
    layer = R[word[0]]
    for name in word[1:]:
        right = R[name]
        layer = {(l,t,a,d,h|g) for l,r,a,b,h in layer for s,t,c,d,g in right
                 if r==s and (b|c).bit_count()>=3}
    return any(l==r and (a|b).bit_count()>=3 and h.bit_count()>=3
               for l,r,a,b,h in layer)

R = {name:records(text) for name,text in tiles.items()}
L = {name:relation(r) for name,r in R.items()}
basis = minimal({A:(name,) for name,A in L.items()})
assert len(basis) == len(tiles) == 10
right = {name:multiplier(A) for name,A in L.items()}
front,history = basis,{}
for k in range(1,21):
    counts = {A:(reduce(or_,(A[s] for s in triples),0)&diag).bit_count()
              for A in front}
    print("length",k,"minimal products",len(front),
          "distinct accepting start states: histogram",sorted(Counter(counts.values()).items()),
          flush=True)
    if k>=3:
        if not all(counts.values()):
            word = next(front[A] for A in front if counts[A]==0)
            print("REJECTED:",word,"tiles in order:",[tiles[s] for s in word],flush=True)
            print("literal records check:",literal_accepts(word,R),flush=True)
            break
        # A dominated prefix can be replaced by an explored, no-longer prefix.
        # Multiplication preserves inclusion even after appending any suffix.
        fresh = {A:w for A,w in front.items() if not any(below(B,A) for B in history)}
        print("previously undominated",len(fresh),list(fresh.values()),flush=True)
        if not fresh:
            print("CLOSED: every cyclic joint word of length >=3 has a valid coloring.",flush=True)
            break
        history = minimal({**history,**fresh})
        front = fresh
    if len(front)*len(tiles)>6000 or k==20:
        print("Stopped without closure.",flush=True)
        break
    nxt = {}
    for A,w in front.items():
        for name,times in right.items():
            nxt.setdefault(times(A),w+(name,))
    front = minimal(nxt)

for word in (("W","W","W","W","W"),("N7","N2","W"),("N2","N7","P59")):
    A = L[word[0]]
    for name in word[1:]:
        A = right[name](A)
    assert bool(reduce(or_,(A[s] for s in triples),0)&diag) == literal_accepts(word,R)
    print("literal-mask cross-check",word,literal_accepts(word,R),flush=True)
```
