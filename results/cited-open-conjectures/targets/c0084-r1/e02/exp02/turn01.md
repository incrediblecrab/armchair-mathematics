```python
from collections import Counter

# (a,b,c,d,p,q) acts by (a*u+b*v+p, c*u+d*v+q).
I2 = (1, 0, 0, 1)
e = I2 + (0, 0)
S = [(-1,0,0,1,2,0), (0,1,1,0,0,0), (1,0,0,-1,0,0)]
D = [(0,1,1,0), (0,-1,-1,0)]  # u-v=2k, u+v=2k

def mul(g, h):
    a,b,c,d,p,q = g
    A,B,C,F,P,Q = h
    return (a*A+b*C, a*B+b*F, c*A+d*C, c*B+d*F,
            a*P+b*Q+p, c*P+d*Q+q)

def inv(g):
    a,b,c,d,p,q = g
    return (a,c,b,d,-a*p-c*q,-b*p-d*q)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

# Exact length ball, with one shortest product-order word per element.
G, word, parent, index = [e], [()], [-1], {e: 0}
for x,g in enumerate(G):
    if len(word[x]) == 26:
        continue
    for s,gs in enumerate(S):
        h = mul(g,gs)
        if h not in index:
            index[h] = len(G)
            G.append(h)
            word.append(word[x]+(s,))
            parent.append(x)

n = len(G)
L = list(map(len,word))
B = [1 << x for x in range(n)]
R = [[index.get(mul(g,s),-1) for s in S] for g in G]
M = sum(B[x] for x in range(n)
        if all(R[x][s] >= 0 and L[R[x][s]] < L[x] for s in (0,2)))

# Subword intervals. Deleting a letter evaluates the remaining product,
# without assuming that product still has length L[x]-1.
ideal, down, up = [0]*n, [0]*n, [0]*n
ideal[0] = 1
for x in range(1,n):
    p, s = parent[x], word[x][-1]
    m = ideal[p]
    for v in bits(ideal[p]):
        z = R[v][s]
        assert z >= 0
        m |= B[z]
    ideal[x] = m
    for j in range(L[x]):
        z = 0
        for i,t in enumerate(word[x]):
            if i != j:
                z = R[z][t]
                assert z >= 0
        assert L[z] < L[x] and m & B[z]
        down[x] |= B[z]
        up[z] |= B[x]
    assert down[x].bit_count() == L[x]
adj = [a|b for a,b in zip(down,up)]

# Independently recognize x^{-1}z geometrically, not by deletion or lifting.
# The W-translations in each diagonal H have the same possible offsets
# as its reflections: (2k,-2k) or (2k,2k), respectively.
even = [[0,0] for _ in G]
odd = [[0,0] for _ in G]
maxup = [0]*n
for x,g in enumerate(G):
    gi = inv(g)
    neighbors = 0
    for z,h in enumerate(G):
        r = mul(gi,h)
        A, p, q = r[:4], r[4], r[5]
        if A == I2:
            if p == -q:
                even[x][0] |= B[z]
            if p == q:
                even[x][1] |= B[z]
        diag0 = A == D[0] and p == -q
        diag1 = A == D[1] and p == q
        if diag0:
            odd[x][0] |= B[z]
        if diag1:
            odd[x][1] |= B[z]
        if (diag0 or diag1 or (A == (-1,0,0,1) and q == 0)
                or (A == (1,0,0,-1) and p == 0)):
            neighbors |= B[z]
            if L[z] > L[x] and M & B[z]:
                maxup[x] |= B[z]
    assert neighbors == adj[x] and maxup[x] == (up[x] & M)

def name(x):
    return ''.join(map(str,word[x])) or 'e'

stats = Counter()
active_lengths = Counter()
detector_counts = Counter()
slice_hist = Counter()
diag_positive_hist = Counter()
examples = {}

for w in bits(M):
    I = ideal[w]
    top = L[w]
    deg = {z:(I & adj[z]).bit_count() for z in bits(I)}
    assert min(deg.values()) == top == deg[w]
    pos = sum(B[z] for z,d in deg.items() if d > top)
    # x is in "below" iff some positive vertex (maximal or not) is >= x.
    below = 0
    for z in bits(pos):
        below |= ideal[z]

    stats['tops'] += 1
    for x in bits(I & M):
        stats['maximal_pairs'] += 1
        if deg[x] != top:
            continue
        stats['zero_starts'] += 1
        det = maxup[x] & I & pos
        active = bool(below & B[x])
        if active:
            stats['zero_with_positive_above'] += 1
            active_lengths[top] += 1
            detector_counts[det.bit_count()] += 1
            witness = next(z for z in bits(pos) if ideal[z] & B[x])
            examples.setdefault('active',(w,x,witness))
            if not det:
                stats['failures'] += 1
                examples.setdefault('failure',(w,x,witness))
        else:
            assert not det

        saw_diag = saw_gain_nonmax = False
        for f in (0,1):
            E = (I & even[x][f]).bit_count()
            O = (I & odd[x][f]).bit_count()
            for y in bits(I & up[x] & odd[x][f]):
                ym = bool(B[y] & M)
                slice_hist[E-O] += 1
                if deg[y] > top:
                    saw_diag = True
                    diag_positive_hist[(E,O,ym,deg[y]-top)] += 1
                    if not ym:
                        examples.setdefault('nonmax_positive_diagonal',(w,x,y))
                    if E > O:
                        stats['positive_diagonal_edges_with_gain'] += 1
                        if not ym:
                            saw_gain_nonmax = True
                            stats['nonmax_positive_diagonal_edges_with_gain'] += 1
                            examples.setdefault('nonmax_positive_diagonal_gain',(w,x,y))
                            if not det:
                                examples.setdefault('mechanism_counterexample',(w,x,y))
                elif E > O:
                    stats['gain_without_full_positive_endpoint'] += 1
        stats['starts_with_positive_diagonal'] += int(saw_diag)
        stats['starts_with_nonmax_positive_diagonal_gain'] += int(saw_gain_nonmax)

print('ball size:',n)
print('totals:',{k:stats[k] for k in (
    'tops','maximal_pairs','zero_starts','zero_with_positive_above','failures',
    'starts_with_positive_diagonal','positive_diagonal_edges_with_gain',
    'starts_with_nonmax_positive_diagonal_gain','nonmax_positive_diagonal_edges_with_gain',
    'gain_without_full_positive_endpoint')})
print('active zero starts by top length:', sorted(active_lengths.items()))
print('active zero starts by number of actual maximal positive detectors:',sorted(detector_counts.items()))
print('all upward diagonal edges from zero starts by E-O:',sorted(slice_hist.items()))
print('positive diagonal edges by (E,O,y_in_M,q_y):',sorted(diag_positive_hist.items()))

shown = set()
for label in ('mechanism_counterexample','failure','nonmax_positive_diagonal_gain',
              'nonmax_positive_diagonal','active'):
    if label not in examples or examples[label] in shown:
        continue
    w,x,y = examples[label]
    shown.add((w,x,y))
    I = ideal[w]
    degree = lambda z: (adj[z] & I).bit_count()
    r = mul(inv(G[x]),G[y])
    print(label, 'words (w,x,y):',tuple(map(name,(w,x,y))),
          'lengths:',(L[w],L[x],L[y]),'interval size:',I.bit_count(),
          'degrees (x,y):',(degree(x),degree(y)), 'y_in_M:',bool(B[y]&M),
          'right displacement:',r)
    print('all actual maximal upward neighbors (word,degree):',
          [(name(z),degree(z)) for z in bits(maxup[x]&I)])
    for f in (0,1):
        if B[y] & odd[x][f]:
            def offsets(mask):
                return sorted(mul(inv(G[x]),G[z])[4]//2 for z in bits(I & mask))
            print('diagonal family:',('u-v=2k','u+v=2k')[f],
                  'translation k:',offsets(even[x][f]),'reflection k:',offsets(odd[x][f]))
```
