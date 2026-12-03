```python
from itertools import combinations
from time import monotonic
import numpy as np

start = monotonic()
deadline = start + 267
n, Q = 28, 376740
edges = list(combinations(range(1, n+1), 2))
m = len(edges)
eid = np.zeros((29, 29), dtype=np.uint16)
for t, (i,j) in enumerate(edges):
    eid[i,j] = eid[j,i] = t

flips = {(i,j) for i,js in {
    1:(25,26), 2:(7,8), 3:(8,), 4:(6,7,8,25,26), 5:(6,7,8,9,25,26),
    21:(25,27), 22:(25,26,27), 23:(25,26)
}.items() for j in js}
def hint_colour(i,j):
    a,b = i-int(i>6), j-int(j>6)
    return a!=b and ((b-a>=5) ^ ((a,b) in flips))
hint = np.array([hint_colour(i,j) for i,j in edges]+[False], dtype=np.bool_)

S = np.array(list(combinations(range(1,29),6)),dtype=np.uint8)
assert S.shape == (Q,6)
a,b,c,d,e,f = S.T
F = np.full((2*Q,6),m,dtype=np.uint16)
F[:Q] = np.stack((eid[a,b],eid[b,c],eid[c,d],eid[d,e],eid[e,f],eid[a,f]),1)
F[Q:,:5] = np.stack((eid[a,f],eid[b,f],eid[b,e],eid[c,e],eid[c,d]),1)
# A zero 3-bit counter means precisely that this original clause is violated:
# for MC it stores (2 + number of red edges) modulo 8, for AP just #red.
initial = hint[F].sum(1,dtype=np.uint8)
headsizes = np.r_[initial[:Q],5-initial[Q:]]
initial[:Q] = (initial[:Q]+2)%8
order = np.argsort(-headsizes.astype(np.int16),kind="stable")
F, initial = F[order], initial[order]
iscycle = order < Q
del S,a,b,c,d,e,f

def big(bits):
    return int.from_bytes(np.packbits(bits,bitorder="little"),"little")

root = tuple(big((initial>>j)&1) for j in range(3))
full = (1<<(2*Q))-1
rootbad = full ^ (root[0]|root[1]|root[2])
assert rootbad.bit_count()==2

# Index *all* clauses by edge, for exact bit-parallel SAT updates.
raw = np.zeros((m+1,(2*Q+7)//8),dtype=np.uint8)
q = np.arange(2*Q,dtype=np.int32)
for j in range(6):
    np.bitwise_or.at(raw,(F[:,j],q>>3),np.left_shift(np.uint8(1),(q&7).astype(np.uint8)))
inc = [int.from_bytes(row,"little") for row in raw[:m]]
del raw,q
bits = [1<<t for t in range(m)]+[0]
# When a clause is violated, a not-yet-changed edge can repair it iff its
# original literal was false. Precompute these edge sets, not assignments.
eligible = np.where((hint[F]==iscycle[:,None]) & (F!=m),F,m)
heads = [sum(bits[t] for t in row) for row in eligible.tolist()]
del eligible,F
universe = (1<<m)-1

def independent(changed):
    red = {ij for t,ij in enumerate(edges) if bool(hint[t]) ^ bool(changed&bits[t])}
    mc,ap = [],[]
    for z in combinations(range(1,29),6):
        a,b,c,d,e,f=z
        if all(x in red for x in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f))):
            mc.append(z)
        if all(x not in red for x in ((a,f),(b,f),(b,e),(c,e),(c,d))):
            ap.append(z)
    return sorted(red),mc,ap

class Wall(Exception): pass
class Found(Exception): pass
nodes = 0
best = 2
def search(left, free, changed, b0,b1,b2):
    global nodes,best
    nodes += 1
    if not nodes%256 and monotonic()>=deadline:
        raise Wall
    bad = full ^ (b0|b1|b2)
    if not bad or (best==2 and bad.bit_count()==1):
        red,mc,ap = independent(changed)
        assert len(mc)+len(ap)==bad.bit_count()
        best = len(mc)+len(ap)
        print("improved: toggles from duplicate-6 phase",
              [ij for t,ij in enumerate(edges) if changed&bits[t]],
              "checked 376740 sextuples; MC",mc,"AP",ap,flush=True)
        if not best:
            print("RED =",red,flush=True)
            raise Found
    if not left:
        return

    # Disjoint repair sets require distinct future phase discrepancies.
    todo = bad
    packed = 0
    shortest = 7
    while todo:
        row = todo.bit_length()-1
        moves = heads[row] & free
        packed += 1
        if not moves or packed>left:
            return
        size = moves.bit_count()
        if size<shortest:
            shortest, branch = size,moves
        overlap = 0
        while moves:
            bit = moves & -moves
            overlap |= inc[bit.bit_length()-1]
            moves ^= bit
        todo &= ~overlap

    # Partition by the FIRST changed edge of the selected violated clause.
    # No edge is fixed at the root. Every full satisfying assignment is in
    # precisely one child consistent with its distance from the phase.
    while branch:
        bit = branch & -branch
        t = bit.bit_length()-1
        branch ^= bit
        free ^= bit
        hit = inc[t]
        if hint[t]:
            carry = hit & ~b0
            carry2 = carry & ~b1
        else:
            carry = hit & b0
            carry2 = carry & b1
        search(left-1,free,changed|bit,b0^hit,b1^carry,b2^carry2)

print("unrestricted SAT by iterative phase discrepancy:",
      m,"edge variables,",2*Q,"original clauses, 0 fixed edges",flush=True)
proved = -1
try:
    for radius in range(m+1):
        before = nodes
        search(radius,universe,0,*root)
        proved = radius
        print("exhausted Hamming radius",radius,"nodes this pass",nodes-before,
              "elapsed",round(monotonic()-start,1),flush=True)
except Wall:
    print("timeout at radius",proved+1,"total search nodes",nodes,
          "any avoiding colouring must differ from the phase on at least",
          proved+1,"edges; unrestricted feasibility unresolved",flush=True)
except Found:
    pass
```
