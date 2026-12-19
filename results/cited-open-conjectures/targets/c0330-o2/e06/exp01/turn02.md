```python
import gzip, json
from itertools import combinations
from collections import Counter
from math import comb

with gzip.open("/tmp/p6_m11_profiles_hfsrfq5e.jsonl.gz", "rt") as fp:
    profiles = [json.loads(line) for line in fp]
assert Counter(p[0] for p in profiles) == {4:18, 5:8, 6:3, 7:1}

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def witness(N, s):
    # A center vertex needs s-1 other center vertices and six path vertices.
    full = (1 << len(N))-1
    high = sum(1 << i for i,h in enumerate(N) if h.bit_count() >= s+5)
    def extend(i, unused, left):
        if not left:
            return (i,)
        for j in bits(N[i] & unused):
            p = extend(j, unused ^ (1 << j), left-1)
            if p is not None:
                return (i,) + p
        return None
    def centers(chosen, avail, common, left):
        if common.bit_count() < left+6:
            return None
        if not left:
            for i in bits(common):
                p = extend(i, common ^ (1 << i), 5)
                if p is not None:
                    return tuple(bits(chosen)), p
            return None
        while avail.bit_count() >= left:
            b = avail & -avail
            i = b.bit_length()-1
            avail ^= b
            w = centers(chosen | b, avail & N[i], common & N[i], left-1)
            if w is not None:
                return w
        return None
    return centers(0, high, full, s)

def toggle(N, i, j):
    N[i] ^= 1 << j
    N[j] ^= 1 << i

def check_witness(N, s, w, added=None):
    C, P = w
    assert len(C)==s and len(P)==6 and len(set(C+P))==s+6
    edges = list(combinations(C,2)) + [(i,j) for i in C for j in P] + list(zip(P,P[1:]))
    assert all(N[i] & (1 << j) for i,j in edges)
    if added is not None:
        assert any({i,j}==set(added) for i,j in edges)

# Positive control for the join checker, including the use of each added edge.
control = [0]*15
for i,j in combinations(range(15),2):
    if i < 4:
        toggle(control,i,j)
for i,j in [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(1,10)]:
    toggle(control,i+4,j+4)
assert witness(control,4) is None
repaired = 0
for i,j in combinations(range(15),2):
    if not (control[i] >> j & 1):
        toggle(control,i,j)
        check_witness(control,4,witness(control,4),(i,j))
        toggle(control,i,j)
        repaired += 1
assert repaired==45
print("join positive control: 60 edges, free, 45/45 certified repairs",flush=True)

choices = [[[(sum(1 << j for j in js),js) for js in combinations(range(i+1,8),t)]
            for t in range(8-i)] for i in range(8)]

def x_graphs(req, Q):
    # Labelled enumeration: at row i choose all its higher-numbered neighbors.
    R = [0]*8
    def gen(i, used):
        if i==8:
            yield R,used
            return
        left = Q-used
        deficit = [max(0,req[j]-R[j].bit_count()) for j in range(i,8)]
        total = sum(deficit)
        if total > 2*left or max(deficit)>7-i:
            return
        lo = deficit[0]
        tight = total==2*left
        forbidden = sum(1 << j for j in range(i+1,8) if not deficit[j-i]) if tight else 0
        for t in range(lo, 1+(lo if tight else min(left,7-i))):
            for M,js in choices[i][t]:
                if M & forbidden:
                    continue
                R[i] ^= M
                for j in js:
                    R[j] ^= 1 << i
                yield from gen(i+1,used+t)
                for j in js:
                    R[j] ^= 1 << i
                R[i] ^= M
    yield from gen(0,0)

stats = {s:Counter() for s in range(4,13)}
qhist = {s:Counter() for s in stats}
for ix,(s,E,A,Q) in enumerate(profiles,1):
    d = s+2
    v = d
    offset = d+1
    n = s+11
    B = comb(s,2)+11*s
    base = [0]*n
    for i,j in combinations(range(d+1),2):
        toggle(base,i,j)
    for i,j in E:
        toggle(base,i,j)
    for x,M in enumerate(A,offset):
        for i in range(d):
            if not (M >> i & 1):
                toggle(base,i,x)
    fixed_missing = ([("D",i,j) for i,j in E] +
                     [("root",v,x) for x in range(offset,n)] +
                     [("cut",i,x) for x,M in enumerate(A,offset) for i in bits(M)])
    count = stats[s]
    before = count["tested"]
    for R,q in x_graphs([M.bit_count() for M in A],Q):
        N = base.copy()
        for i,M in enumerate(R,offset):
            N[i] |= M << offset
        assert min(row.bit_count() for row in N)==d
        nedges = sum(row.bit_count() for row in N)//2
        assert nedges==B+19-len(E)-sum(M.bit_count() for M in A)+q < B+10
        count["tested"] += 1
        qhist[s][q] += 1
        if witness(N,s) is not None:
            count["contains"] += 1
            continue
        count["free"] += 1
        missing = fixed_missing + [("X",offset+i,offset+j) for i,j in combinations(range(8),2)
                                   if not (R[i] >> j & 1)]
        assert len(missing)==comb(n,2)-nedges
        cert = []
        for kind,i,j in missing:
            toggle(N,i,j)
            w = witness(N,s)
            if w is not None:
                check_witness(N,s,w,(i,j))
            toggle(N,i,j)
            if w is None:
                count["failed_"+kind] += 1
                break
            cert.append(((i,j),w))
        else:
            count["saturated"] += 1
            print("COUNTEREXAMPLE",json.dumps({
                "s":s,"k":6,"n":n,"size":nedges,"rhs":B+10,
                "edges":[(i,j) for i,j in combinations(range(n),2) if N[i] >> j & 1],
                "repairs":cert}),flush=True)
    print("profile",ix,"s",s,"f",len(E),"a",sum(M.bit_count() for M in A),
          "Q",Q,"labelled X-graphs",count["tested"]-before,flush=True)
for s in stats:
    print("s",s,dict(stats[s]),"actual q histogram",sorted(qhist[s].items()),flush=True)
```
