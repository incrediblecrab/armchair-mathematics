```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from math import comb
import numpy as np
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

w = np.array([1, 3, 9, 27])
V = np.arange(81)
digits = (V[:, None] // w) % 3
add = ((digits[:, None, :] + digits[None, :, :]) % 3) @ w
neg = (-digits % 3) @ w
sub = add[:, neg]
third = neg[add].tolist()
scale = np.stack((0*V, V, neg), axis=1)
bit = [1 << i for i in range(81)]
lines = [(a, b, third[a][b]) for a, b in combinations(range(81), 2)
         if b < third[a][b]]

# Every support has at least 10 points. A 10-cap has parallel chords:
# 45 pairs, 40 directions. Parallel chords give a parallelogram.
# It spans dimension 4: a plane cap has at most 4 points (five points
# give 10 pairs, but four directions accommodate at most 8). In 3D a
# direction of planes thus contains at most C(4,2)*2+C(2,2)=13 pairs
# inside its three planes. Yet 4*45 > 13*13, counting pairs over directions.
# Normalize the parallelogram to ±e1,±e2 and two further points to e3,e4.
root = (1, 2, 3, 6, 9, 27)
def rooted(S, avail, left, mask):
    if left == 0:
        yield S, mask
        return
    while avail.bit_count() >= left:
        b = avail & -avail
        avail ^= b
        x = b.bit_length()-1
        nxt = avail
        for y in S:
            nxt &= ~bit[third[x][y]]
        yield from rooted(S+(x,), nxt, left-1, mask|b)

def orbit(S):
    mid = defaultdict(list)
    for a, b in combinations(S, 2):
        mid[third[a][b]].append((a, b))
    frames = []
    for c, pairs in mid.items():
        for A, B in combinations(pairs, 2):
            rest = set(S).difference(A+B)
            pq = list(permutations((int(sub[p,c]) for p in rest), 2))
            for U, W in ((A,B), (B,A)):
                for a in U:
                    for b in W:
                        frames.extend((c, sub[a,c], sub[b,c], p, q) for p,q in pq)
    f = np.array(frames, dtype=int)
    im = f[:, 0, None]
    for j in range(4):
        im = add[im, scale[f[:,j+1,None], digits[None,:,j]]]
    indicator = np.zeros(81, np.uint8)
    indicator[list(S)] = 1
    preimage = indicator[im]
    # A singular affine map has fibers divisible by 3, never a preimage of size 10.
    valid = preimage.sum(axis=1) == 10
    packed = np.packbits(preimage[valid], axis=1, bitorder="little")
    masks = {int.from_bytes(row.tobytes(), "little") for row in packed}
    assert int(valid.sum()) % len(masks) == 0
    return masks, int(valid.sum()) // len(masks)

rm = sum(bit[g] for g in root)
av = ((1 << 81)-1) ^ rm
for a,b in combinations(root,2):
    av &= ~bit[third[a][b]]
seen, reps = set(), []
rooted_count = labelled = 0
agl = 81*(81-1)*(81-3)*(81-9)*(81-27)
for S, mask in rooted(root, av, 4, rm):
    rooted_count += 1
    if mask in seen:
        continue
    masks, aut = orbit(S)
    assert mask in masks and seen.isdisjoint(masks) and agl % aut == 0
    seen.update(masks)
    reps.append(S)
    labelled += agl // aut
assert rooted_count == len(seen)
print("10-caps: rooted, affine orbits, labelled =", rooted_count, len(reps), labelled, flush=True)

def initial():
    d = np.zeros((9,81), dtype=np.int64)
    d[0,0] = 1
    return d

def step(d,g):
    e = d.copy()
    e[1:] += d[:-1,sub[:,g]]
    return e

def literal(g,h):
    return int(g)+1+81*(int(h)-1)

def verify_survivor(m,t,L):
    # Independent indexed coefficient computation in tuple coordinates.
    norm = np.zeros(81, int)
    norm[add[V,t]] = m
    seq = [tuple(map(int,digits[g])) for g in range(81) for _ in range(norm[g])]
    kq = L-8
    Z = (0,0,0,0)
    d = [Counter() for _ in range(kq+1)]
    d[0][Z] = 1
    for g in seq:
        for j in range(kq,0,-1):
            for h,n in d[j-1].items():
                d[j][tuple((a+b)%3 for a,b in zip(g,h))] += n
    assert len(seq)==L and all(sum(v[i] for v in seq)%3==0 for i in range(4))
    assert d[8][Z]==d[kq][Z]==0 and sum(d[kq].values())==comb(L,kq)
    print("COUNTEREXAMPLE L =",L,"normalized m[0:81] =",norm.tolist(),
          "indexed N8, Ntarget =",d[8][Z],d[kq][Z],flush=True)

def finish(S,t,L,P,cap,edge,stats):
    base = np.zeros(81,int)
    base[list(S)] = 1
    hi = base.copy()
    hi[P] += cap
    extra = [(literal(g,h),int(g)) for g in P for h in range(base[g]+1,hi[g]+1)]
    pool = IDPool(start_from=163)
    with Solver(name="g3") as sat:
        clause = sat.add_clause
        for g in range(81):
            clause([-literal(g,2),literal(g,1)])
            if base[g]:
                clause([literal(g,1)])
            for h in range(hi[g]+1,3):
                clause([-literal(g,h)])
        for a,b,c in lines:
            clause([-literal(a,1),-literal(b,1),-literal(c,1)])
        for i,j in combinations(range(len(P)),2):
            if not edge[i,j]:
                clause([-literal(P[i],base[P[i]]+1),-literal(P[j],base[P[j]]+1)])
        for cl in CardEnc.equals([v for v,g in extra],bound=L-10,vpool=pool).clauses:
            clause(cl)
        # In this affine frame the required total and the missing eight-sum
        # are both t. Translating all points by +t restores both targets to zero.
        residual = (digits[t]-digits[list(S)].sum(axis=0))%3
        for axis in range(4):
            states = [pool.id() for _ in range(3)]
            clause([states[0]])
            for v,g in extra:
                a = int(digits[g,axis])
                if not a:
                    continue
                new = [pool.id() for _ in range(3)]
                for j in range(3):
                    clause([-states[j],v,new[j]])
                    clause([-states[j],-v,new[(j+a)%3]])
                states = new
            for j in range(3):
                if j != residual[axis]:
                    clause([-states[j]])
        while sat.solve():
            stats["SAT models"] += 1
            pos = set(v for v in sat.get_model() if v>0)
            m = np.array([sum(literal(g,h) in pos for h in (1,2)) for g in range(81)])
            seq = np.repeat(V,m).tolist()
            assert len(seq)==L and np.array_equal(digits[seq].sum(axis=0)%3,digits[t])
            history = [initial()]
            for g in seq:
                history.append(step(history[-1],g))
            j,h = (6,0) if L==23 and history[-1][6,0] else (8,t)
            if not history[-1][j,h]:
                verify_survivor(m,t,L)
                return True
            used = Counter()
            for i in range(L-1,-1,-1):
                if not history[i][j,h]:
                    g = seq[i]
                    h = int(sub[h,g])
                    j -= 1
                    used[g] += 1
            assert (j,h)==(0,0)
            clause([-literal(g,n) for g,n in used.items()])
    stats["SAT UNSAT"] += 1
    return False

for L in (20,23):
    stats = Counter()
    for S in reps:
        d = initial()
        for g in S:
            d = step(d,g)
        assert all(int(d[j].sum())==comb(10,j) for j in range(9))
        if L==23 and d[6,0]:
            stats["seeds already containing six"] += 1
            continue
        base = np.zeros(81,int)
        base[list(S)] = 1
        ok = np.ones(81,bool)
        for a,b in combinations(S,2):
            ok[third[a][b]] = False
        if L==23:
            ok &= d[5,neg]==0
        for t in np.flatnonzero(d[8]==0):
            stats["seed/target holes"] += 1
            # One extra term must avoid all seed seven-sum completions.
            P = V[ok & (d[7,sub[t]]==0)]
            if (2-base[P]).sum() < L-10:
                stats["single-term capacity cuts"] += 1
                continue
            # Two extras must avoid every seed six-sum completion. Peel
            # vertices whose entire compatible neighborhood has too little mass.
            sums = add[P[:,None],P[None,:]]
            edge = d[6,sub[t,sums]]==0
            if L==23:
                edge &= d[4,neg[sums]]==0
            cap = np.minimum(2-base[P],1+edge.diagonal().astype(int))
            np.fill_diagonal(edge,False)
            while cap.sum() >= L-10:
                keep = cap + edge @ cap >= L-10
                if keep.all():
                    break
                P,cap,edge = P[keep],cap[keep],edge[np.ix_(keep,keep)]
            if cap.sum() < L-10:
                stats["pair capacity cuts"] += 1
                continue
            stats["SAT branches"] += 1
            if finish(S,int(t),L,P,cap,edge,stats):
                raise SystemExit
    print("EXHAUSTED length",L,dict(stats),flush=True)
```
