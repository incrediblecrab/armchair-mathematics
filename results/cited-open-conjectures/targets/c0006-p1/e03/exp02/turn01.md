```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
import numpy as np

start = monotonic()
I = range(5)

# Start from a globally maximal triangle-free extension. The good-pentagon
# argument in the question applies AFTER extension, so even a witness initially
# presented with two exceptions is covered by the zero/one-exception census.
def sizes(total):
    for cuts in combinations(range(1, total), 4):
        ends = (0,) + cuts + (total,)
        p = tuple(b-a for a,b in zip(ends, ends[1:]))
        if all(p[i]+p[(i+2)%5] <= 8 for i in I):
            yield p

def graph(p, h=None):
    typ = [i for i in I for _ in range(p[i])]
    n = len(typ) + (h is not None)
    marked = ([False]*len(typ) if h is None else
              [s < h[i] for i in I for s in range(p[i])])
    R = [0]*n
    for a,b in combinations(range(n),2):
        red = (marked[a] if b == len(typ) else
               (typ[a]-typ[b])%5 in (1,4) and not (marked[a] and marked[b]))
        if red:
            R[a] |= 1<<b
            R[b] |= 1<<a
    return R

def census_ok(R):
    m = sum(r.bit_count() for r in R)//2
    if m < 78 or max(r.bit_count() for r in R)>8:
        return False
    for i,j in combinations(range(len(R)),2):
        common = bool(R[i]&R[j])
        if R[i]>>j&1:
            assert not common
        elif not common:
            return False  # not globally maximal
    def independent(S,k):
        if k == 0:
            return True
        while S.bit_count() >= k:
            bit = S & -S
            S ^= bit
            if independent(S & ~R[bit.bit_length()-1], k-1):
                return True
        return False
    return not independent((1<<len(R))-1,9)

survivors = []
for p in sizes(20):
    if census_ok(graph(p)):
        survivors.append((p,None))
max_genuine = -1
for p in sizes(19):
    # The unique cycle neighbour is in type 0. Types 1,4 cannot
    # meet the exception. Types 2,3 each have an unmarked cycle vertex.
    if p[1]+p[4]+1 > 8:
        continue
    for a,b,c in product(range(1,p[0]+1), range(p[2]), range(p[3])):
        h = (a,0,b,c,0)
        R = graph(p,h)
        if b and c:
            max_genuine = max(max_genuine, sum(r.bit_count() for r in R)//2)
        if census_ok(R):
            survivors.append((p,h))
print("maximal survivors (type sizes, exceptional neighbour counts):", survivors,
      "max edges when both types 2 and 3 meet the exception:", max_genuine, flush=True)

# For the balanced blow-up relabel types in BLUE cycle order: blue means
# equal types or cyclic distance 1. First compute every feasible projection
# on three consecutive blue types, without assuming any blocks in the order.
def triple_words(prefix, counts):
    if len(prefix)==12:
        yield prefix
        return
    for i in range(3):
        if counts[i]<4:
            counts[i]+=1
            yield from triple_words(prefix+(i,), counts)
            counts[i]-=1

W = np.array(list(triple_words((),[0]*3)),dtype=np.int8)
ranks = [0,8,1,7,2,6,3,5,4]
P = np.array(list(combinations(range(12),9)))[:,ranks]
good = []
for block in np.array_split(W, 100):
    blue = np.ones((len(block),len(P)), dtype=bool)
    for a,b in zip(P.T,P.T[1:]):
        blue &= np.abs(block[:,a]-block[:,b]) != 2
    good.extend(map(tuple,block[~blue.any(axis=1)].tolist()))
print("three-type orders tested / AP9-free:",len(W),len(good),flush=True)

trie = [[-1]*3]
for w in good:
    u = 0
    for a in w:
        if trie[u][a]<0:
            trie[u][a] = len(trie)
            trie.append([-1]*3)
        u = trie[u][a]

# A quick necessary consistency test on pair projections around the pentagon.
pairs = sorted({tuple(int(i in s) for i in range(8)) for s in combinations(range(8),4)})
index = {x:i for i,x in enumerate(pairs)}
T = np.zeros((70,70),dtype=np.int64)
for w in good:
    u = tuple(x for x in w if x!=2)
    v = tuple(x-1 for x in w if x!=0)
    T[index[u],index[v]]=1
walks = int(np.trace(np.linalg.matrix_power(T,5)))
print("allowed pair transitions / closed five-step walks:",T.sum(),walks,flush=True)

N = 20
hits = [0]*(N+1)
word = []
blue_type = [[(i-j)%5 in (0,1,4) for j in I] for i in I]
found = None
class Budget(Exception):
    pass

def search(state, rowbest):
    global found
    d = len(word)
    hits[d] += 1
    if hits[d]%4096==0 and monotonic()-start > 255:
        raise Budget
    if d==N:
        found = tuple(word)
        return True
    for a in (I if d else (0,)):  # transitivity on types, not rotation of the order
        st = list(state)
        for j,k in (((a+1)%5,0),(a,1),((a-1)%5,2)):
            st[j] = trie[st[j]][k]
            if st[j]<0:
                break
        else:
            # Append a new right endpoint. A(i,j) starts i,j and shrinks
            # inward; B(i,j) starts j,i. On blue ij, A=1+max B(k,j),
            # B=1+max A(i,k), i<k<j, with empty maximum 1.
            rb = rowbest.copy()
            col = 1
            for i in range(d-1,-1,-1):
                if blue_type[word[i]][a]:
                    A,B = 1+col,1+rowbest[i]
                    if A>=9:
                        break
                    rb[i] = max(rb[i],A)
                    col = max(col,B)
            else:
                word.append(a)
                if search(st,rb+[1]):
                    return True
                word.pop()
    return False

if walks==0:
    print("BALANCED UNSAT by triple projections alone")
else:
    try:
        sat = search([0]*5,[])
        print("BALANCED", "SAT" if sat else "UNSAT", "nodes by depth:",hits,flush=True)
    except Budget:
        print("BALANCED search incomplete; nodes by depth:",hits,flush=True)
if found is not None:
    def red(i,j):
        return not blue_type[found[i]][found[j]]
    triangles = sum(red(a,b) and red(b,c) and red(a,c)
                    for a,b,c in combinations(range(20),3))
    paths = sum(all(not red(q[a],q[b]) for a,b in zip(ranks,ranks[1:]))
                for q in combinations(range(20),9))
    print("ordered type word:",found,"red iff types differ by +/-2 mod 5",
          "triples / nine-tuples: 1140 / 167960; forbidden counts:",triangles,paths)
print("elapsed seconds:",round(monotonic()-start,2))
```
