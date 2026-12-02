```python
from itertools import product
from collections import Counter
from math import factorial, prod
from hashlib import sha256

# Independent coverage audit: encode components as words, count both orbits
# and labeled forests with the two gateway labels fixed.
def canon(words):
    return tuple(sorted(min(w, w[::-1]) for w in words))

def automorphisms(words):
    return prod(factorial(n) for n in Counter(words).values()) * prod(
        2 if len(w) > 1 and w == w[::-1] else 1 for w in words)

shapes = set()
for i in range(1, 15):
    for j in range(i, 16-i):
        k = 16-i-j
        if k < j:
            continue
        for starts in product(range(2), repeat=3):
            words = tuple(''.join('rc'[(s+d)%2] for d in range(n))
                          for s,n in zip(starts,(i,j,k)))
            if sum(w.count('r') for w in words) == 8:
                shapes.add(canon(words))

orbits = set()
for words in shapes:
    marks = [(i,j,ch) for i,w in enumerate(words) for j,ch in enumerate(w)]
    admissible = 0
    for i,j,ch in marks:
        if ch != 'r':
            continue
        for k,l,dh in marks:
            if dh != 'c' or (i == k and abs(j-l) == 1):
                continue
            admissible += 1
            ws = [list(w) for w in words]
            ws[i][j],ws[k][l] = 'R','C'
            orbits.add(canon(tuple(map(''.join,ws))))
    assert admissible == 51

def support(words):
    nr = nc = 0
    edges = []
    for w in words:
        seq = []
        for ch in w:
            if ch.lower() == 'r':
                seq.append(nr)
                if ch == 'R':
                    gr = nr
                nr += 1
            else:
                seq.append(nc)
                if ch == 'C':
                    gc = nc
                nc += 1
        for j,(a,b) in enumerate(zip(seq,seq[1:])):
            edges.append((a,b) if w[j].lower() == 'r' else (b,a))
    assert (nr,nc,len(edges)) == (8,8,13) and (gr,gc) not in edges
    masks = [0,0,0]
    for reverse in (False,True):
        es = [(b,a) for a,b in edges] if reverse else edges
        g,h = (gc,gr) if reverse else (gr,gc)
        rows = [0]*8
        for a,b in es+[(g,h)]:
            rows[a] |= 1<<b
        # Enumerate ALL nonempty pure sides, including sizes one and two.
        for U in range(1,256):
            union = unique = demand = maxd = 0
            for r,adj in enumerate(rows):
                if U>>r & 1:
                    unique = (unique & ~adj) | (adj & ~union)
                    union |= adj
                    d = 5-adj.bit_count()
                    demand += d
                    maxd = max(maxd,d)
            p = U.bit_count()+3-union.bit_count()
            # A tight U needs exactly p distinct low neighbors. Each row
            # must fit there; this first filter does not use a matching.
            if not maxd <= p <= 7 or not unique:
                continue
            hit = sum(1<<j for j,(a,b) in enumerate(es)
                      if U>>a & 1 and unique>>b & 1)
            masks[0] |= hit
            # All rows of U except its possible gateway match low.
            if p < U.bit_count()-((U>>g)&1):
                continue
            masks[1] |= hit
            # Any p low columns can receive at most this many entries
            # from high rows (their margins are 4,4,4,4,4,3,3).
            if demand <= 4*p-max(0,p-5):
                masks[2] |= hit
    return tuple(m.bit_count() for m in masks)

hist = [Counter() for _ in range(3)]
labeled = [Counter() for _ in range(3)]
digest = sha256()
for words in sorted(orbits):
    scores = support(words)
    aut = automorphisms(words)
    weight, rem = divmod(factorial(7)**2, aut)
    assert rem == 0
    for i,x in enumerate(scores):
        hist[i][x] += 1
        labeled[i][x] += weight
    digest.update(('|'.join(words)+':'+','.join(map(str,scores))+'\n').encode())
unmarked_labeled = sum(factorial(8)**2//automorphisms(s) for s in shapes)
marked_labeled = sum(labeled[-1].values())
assert 64*marked_labeled == 51*unmarked_labeled
print("unmarked / marked orbits:",len(shapes),len(orbits))
print("labeled forests before / after fixing a nonadjacent gateway pair:",
      unmarked_labeled,marked_labeled)
for name,h in zip(("single-row capacity","plus matching bound","plus low-column capacity"),hist):
    print(name, "support upper bound : orbit count",sorted(h.items()))
print("final upper bound : labeled count", sorted(labeled[-1].items()))
print("audit SHA256:",digest.hexdigest())
```
