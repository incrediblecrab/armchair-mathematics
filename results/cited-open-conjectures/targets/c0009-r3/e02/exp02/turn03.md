```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

def audit_orders():
    # An independent interval DP: L(i,j) starts i,j; R(i,j) starts j,i.
    # After the first edge, the next vertex must be strictly inside (i,j).
    words = []
    for I in combinations(range(12), 4):
        for J in combinations(sorted(set(range(12)) - set(I)), 4):
            w = [2]*12
            for i in I: w[i] = 0
            for j in J: w[j] = 1
            words.append(w)
    W = np.array(words, dtype=np.int8)
    L = np.zeros((12,12,len(W)), dtype=np.uint8)
    R = np.zeros_like(L)
    for gap in range(1,12):
        for i in range(12-gap):
            j = i+gap
            red = abs(W[:,i]-W[:,j]) != 2
            L[i,j] = red * np.maximum(2, 1+R[i+1:j,j].max(axis=0, initial=0))
            R[i,j] = red * np.maximum(2, 1+L[i,i+1:j].max(axis=0, initial=0))
    longest = np.maximum(L.max(axis=(0,1)), R.max(axis=(0,1)))
    good = W[longest<9].tolist()
    print("Maximum reflective red path distribution on the 34650 local orders:",
          sorted(Counter(map(int,longest)).items()), flush=True)

    # Overlapping triples must agree on their shared two-class shuffle.
    pairs = sorted(set(tuple(1 if k in I else 0 for k in range(8))
                       for I in combinations(range(8),4)))
    idx = {p:i for i,p in enumerate(pairs)}
    M = np.zeros((70,70), dtype=np.int64)
    for w in good:
        a = tuple(x for x in w if x != 2)
        b = tuple(x-1 for x in w if x != 0)
        M[idx[a],idx[b]] += 1
    print("Allowed pair-shuffle transitions:", np.count_nonzero(M),
          "closed walks of lengths 1 through 5, counting triple-word choices:",
          [int(np.trace(np.linalg.matrix_power(M,k))) for k in range(1,6)], flush=True)

    # Try keeping only first and last appearances of each of the three letters.
    # Every global layout induces one of 10!/2^5 orders on these ten events.
    def endpoints(w):
        keep = sorted({w.index(c) for c in set(w)} |
                      {len(w)-1-w[::-1].index(c) for c in set(w)})
        return tuple(w[i] for i in keep)
    patterns = {endpoints(w) for w in good}
    translate = [[(c-i)%5 for c in range(5)] for i in range(5)]
    hist = Counter()
    def ends_dfs(w, counts):
        if len(w)==10:
            hits = 0
            for t in translate:
                p = tuple(t[x] for x in w if t[x]<3)
                hits += p in patterns
            hist[hits] += 1
        else:
            for c in range(5):
                if counts[c]<2:
                    counts[c]+=1
                    w.append(c)
                    ends_dfs(w,counts)
                    w.pop()
                    counts[c]-=1
    ends_dfs([], [0]*5)
    print("Allowed local endpoint patterns:", len(patterns), "of 90",
          "global endpoint orders by number of compatible triples:", sorted(hist.items()),
          flush=True)
    assert sum(hist.values()) == 113400
    if hist[5]==0 or np.trace(np.linalg.matrix_power(M,5))==0:
        print("Independent finite obstruction: no global order can pass all five projections.")
        return

    # Last audit: exhaustive prefix search over arbitrary interleavings, without
    # a SAT solver. A prefix is discarded only if a projected prefix already
    # has no completion in the independently computed table of good words.
    trie = [[-1]*3]
    for w in good:
        s = 0
        for x in w:
            if trie[s][x]<0:
                trie[s][x] = len(trie)
                trie.append([-1]*3)
            s = trie[s][x]
    levels = [0]*21
    def dfs(states, depth):
        levels[depth] += 1
        if depth==20: return
        for c in (range(5) if depth else (0,)):  # rotate the first class to 0
            j,k = (c-1)%5,(c-2)%5
            new = (trie[states[c]][0],trie[states[j]][1],trie[states[k]][2])
            if min(new)<0: continue
            t = list(states)
            t[c],t[j],t[k] = new
            dfs(t,depth+1)
    dfs([0]*5,0)
    print("Exact prefix counts at depths 0..20 (first class fixed):", levels, flush=True)

audit_orders()
```
