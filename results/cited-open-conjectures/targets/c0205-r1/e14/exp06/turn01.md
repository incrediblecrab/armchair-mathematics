```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

n = 9
seed = [394,457,56,387,97,22,52,84,100]
B = [s | (1 << i) for i, s in enumerate(seed)]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def transpose(rows):
    return [sum(1 << i for i,r in enumerate(rows) if r >> j & 1) for j in range(n)]

BT = transpose(B)
E = [9*i+j for i,r in enumerate(B) for j in bits(r)]
P = [s for s in range(512) if s.bit_count() == 3]
ALLP = (1 << len(P)) - 1
pc = [s.bit_count() for s in range(512)]
ok = [[sum(1 << a for a,p in enumerate(P) if pc[s&p] >= t)
       for t in (1,2,3)] for s in range(512)]

def valid_ports(rows):
    union = [0]
    for r in rows:
        union += [v | r for v in union]
    ports = ALLP
    for s in range(1,512):
        need = 3 + pc[s] - pc[union[s]]
        if need > 3:
            return 0
        if need > 0:
            ports &= ok[s][need-1]
            if not ports:
                return 0
    return ports

def matrices(delset):
    r,c = B.copy(),BT.copy()
    for e in delset:
        i,j = divmod(e,9)
        r[i] ^= 1 << j
        c[j] ^= 1 << i
    return r,c

# Third deletions are only single-incidence criticality probes for
# matrices with two deletions; they are not construction candidates.
V = {}
for d in range(4):
    for D in combinations(E,d):
        r,c = matrices(D)
        V[sum(1<<e for e in D)] = valid_ports(r),valid_ports(c)

def perms(i,used,p):
    if i == 9:
        yield p
    else:
        for j in bits(B[i] & ~used):
            yield from perms(i+1,used | (1<<j),p+(j,))
M = list(perms(0,0,()))
ALLM = (1<<len(M))-1
C = [0]*81
for a,m in enumerate(M):
    for i,j in enumerate(m):
        C[9*i+j] |= 1<<a

@lru_cache(maxsize=32768)
def degree_ok(lo,li):
    if pc[lo]+pc[li] > 9:
        return 0
    bad = 0
    for i in bits(lo):
        for j in bits(B[i]&li):
            bad |= C[9*i+j]
    return ALLM ^ bad

@lru_cache(maxsize=32768)
def covered_planes(F):
    # Four binary digits per perfect matching: number of forced
    # incidences it covers (at most nine).
    planes = [0]*4
    for e in bits(F):
        carry = C[e]
        for j in range(4):
            if not carry:
                break
            planes[j],carry = planes[j]^carry,planes[j]&carry
        assert not carry
    return planes

def side_options(v, rows, probes, side):
    for a in bits(v):
        p = P[a]
        low = sum(1<<i for i,r in enumerate(rows) if pc[r]+((p>>i)&1)==4)
        preserved = sum(1<<e for e,pair in probes if pair[side]>>a&1)
        yield p,low,preserved

print("seed incidences, perfect matchings:",len(E),len(M),flush=True)
for d in range(3):
    st = Counter()
    gaps = Counter()
    best = 100
    example = None
    winners = []
    for D in combinations(E,d):
        key = sum(1<<e for e in D)
        st["matrices"] += 1
        v,w = V[key]
        if not (v and w):
            continue
        st["matrices passing both sides"] += 1
        st["expanding port pairs"] += v.bit_count()*w.bit_count()
        r,c = matrices(D)
        surviving = ALLM
        for e in D:
            surviving &= ~C[e]
        probes = [(e,V[key|(1<<e)]) for e in E if not (key>>e&1)]
        incoming = list(side_options(w,c,probes,1))
        for O,lo,left in side_options(v,r,probes,0):
            for I,li,right in incoming:
                eligible = surviving & degree_ok(lo,li)
                if not eligible:
                    continue
                st["degree-admissible pairs"] += 1
                st["degree-admissible matchings with ports"] += eligible.bit_count()
                F = left & right
                possible = eligible
                covered = 0
                planes = covered_planes(F)
                for j in (3,2,1,0):
                    better = possible & planes[j]
                    if better:
                        possible = better
                        covered += 1<<j
                gap = F.bit_count()-covered
                gaps[gap] += 1
                if gap < best or (gap == 0 and len(winners)<8):
                    m = M[(possible & -possible).bit_length()-1]
                    missing = tuple(divmod(e,9) for e in bits(F) if m[e//9] != e%9)
                    assert len(missing)==gap and all(not (lo>>i & li>>j & 1) for i,j in enumerate(m))
                    record = dict(deleted=[divmod(e,9) for e in D], O=list(bits(O)),
                                  I=list(bits(I)), row_to_col=m,
                                  forced=F.bit_count(), unmatched_forced=missing)
                    if gap < best:
                        best,example = gap,record
                    if gap == 0:
                        winners.append(record)
                if gap == 0:
                    st["admissible ported matchings"] += possible.bit_count()
    print("deletions",d,dict(st),flush=True)
    print("minimum unmatched forced incidences per degree-admissible port pair:",
          sorted(gaps.items()),flush=True)
    print("closest:",example,"admissible samples:",winners,flush=True)
```
