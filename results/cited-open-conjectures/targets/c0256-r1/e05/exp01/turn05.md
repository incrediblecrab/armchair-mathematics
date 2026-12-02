```python
from itertools import combinations
from collections import defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

N, W = 256, 161
V = range(1, 128, 2)

def un(t):
    t %= N
    return min(t, N-t)

def ratio(a, b):
    q = b*pow(a, -1, N) % N
    return min(un(q), un(pow(q, -1, N)))

# Compact positive certificates: all unit dilations of just one interval
# per modulus. Test the actual selected triples by bit operations.
positive = set()
full = (1 << N)-1
for m in (8, 16, 32, 64, 128, 256):
    w = (W*m+255)//256
    b = sum(1 << j for j in range(N) if j % m < w)
    assert b.bit_count() >= W
    def rot(s):
        return ((b << s) | (b >> (N-s))) & full
    active = [s for s in V if not b & rot(s) & rot(2*s)]
    cls = {ratio(a,c) for a,c in combinations(active, 2)}
    print("interval", m, w, "new positive classes", sorted(cls-positive), flush=True)
    positive |= cls
negative = sorted({ratio(1,r) for r in V}-{1}-positive)
assert negative == [3,25,37,43,87]

# The remaining independently unchecked negative class was 25. Use a
# separate cardinality encoding, then verify every solver proof addition
# by reverse unit propagation (RUP), independently of the SAT solver.
def cnf25():
    cs = [[-256]]
    top = 256
    def atmost(xs, k):
        nonlocal top
        enc = CardEnc.atmost(xs, bound=k, top_id=top, encoding=EncType.seqcounter)
        cs.extend(enc.clauses)
        top = max(top, enc.nv)
    for s in (1,25):
        for j in range(256):
            cs.append([-1-j, -1-((j+s)%256), -1-((j+2*s)%256)])
        ds = []
        for i in range(1,86):
            xs = [1+((255+(3*i-t)*s)%256) for t in (2,1,0)]
            top += 2
            u,v = top-1,top
            ds.extend([u,v])
            for a,b in combinations(xs, 2):
                cs.append([a,b,u])
            cs.append(xs+[v])
            # Prefix-minimum rotation for step 1. Only the last prefix
            # with a given allowable deficit needs an inequality.
            k = 29*i//256
            if s == 1 and (i == 85 or 29*(i+1)//256 > k):
                atmost(ds,k)
        if s != 1:
            atmost(ds,9)
    return cs

class RUP:
    def __init__(self, formula):
        self.lits = defaultdict(list)
        self.units = []
        for c in formula:
            self.add(c)
    def add(self,c):
        if len(c) == 1:
            self.units.append(c[0])
        else:
            assert len(c) >= 2
            c = list(c)
            self.lits[c[0]].append(c)
            self.lits[c[1]].append(c)
    def conflict(self, clause):
        assigned = set()
        todo = self.units+[-x for x in clause]
        while todo:
            x = todo.pop()
            if -x in assigned:
                return True
            if x in assigned:
                continue
            assigned.add(x)
            w = self.lits[-x]
            i = 0
            while i < len(w):
                c = w[i]
                if c[1] == -x:
                    c[0],c[1] = c[1],c[0]
                assert c[0] == -x
                if c[1] not in assigned:
                    k = next((k for k in range(2,len(c)) if -c[k] not in assigned), None)
                    if k is not None:
                        c[0],c[k] = c[k],c[0]
                        self.lits[c[0]].append(c)
                        w[i] = w[-1]
                        w.pop()
                        continue
                    if -c[1] in assigned:
                        return True
                    todo.append(c[1])
                i += 1
        return False

cs = cnf25()
with Solver(name="glucose4", bootstrap_with=cs, with_proof=True) as s:
    assert s.solve() is False
    proof = s.get_proof()
check = RUP(cs)
adds = 0
done = False
for line in proof:
    if line.startswith("d"):
        continue  # retaining verified redundant clauses is sound
    c = list(map(int,line.split()))
    assert c.pop() == 0 and check.conflict(c)
    adds += 1
    if not c:
        done = True
        break
    check.add(c)
assert done
print("ratio 25 independent encoding: clauses", len(cs), "variables",
      max(abs(x) for c in cs for x in c), "verified RUP additions including empty", adds,
      flush=True)
```
