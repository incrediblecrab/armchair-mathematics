```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

# Full K40 completion test for the first surviving saturated-gap branch:
# six vertices before A, sixteen three-contact outsiders between A and B.
# Reflection covers sixteen vertices before A. No block interleaving fixed.
start = monotonic()
A, B = 6, 23
block = list(range(A, B+1))
inner = block[1:-1]
left = list(range(A))
right = list(range(B+1, 40))
ext = right + left  # clockwise after the block; only for blue constraints
pool = IDPool()
f = []
def v(*key):
    return pool.id(key)
def x(i,j):
    return v("blue",min(i,j),max(i,j))
def card(lits, k, lower=False, guard=()):
    lits = list(lits)
    if (lower and k <= 0) or (not lower and k >= len(lits)):
        return
    if (lower and k > len(lits)) or (not lower and k < 0):
        f.append(list(guard))
        return
    op = CardEnc.atleast if lower else CardEnc.atmost
    enc = op(lits=lits,bound=k,vpool=pool,encoding=EncType.seqcounter)
    f.extend(list(guard)+cl for cl in enc.clauses)

# U is the red K9 containing A, V the red K9 containing B.
# An internal blue edge must go from U to V: CD see the whole
# block, so a forward blue two-edge path in it would close a C5.
V = {i:v("V",i) for i in block}
f.extend([[-V[A]],[V[B]],[x(A,B)]])
card([V[i] for i in inner],8)
card([V[i] for i in inner],8,True)
for i in inner:
    f.extend([[-V[i],x(A,i)],[V[i],-x(A,i)],
              [V[i],x(B,i)],[-V[i],-x(B,i)]])
for i,j in combinations(block,2):
    f.extend([[-x(i,j),-V[i]],[-x(i,j),V[j]]])
# There is a blue perfect matching U -> V: otherwise a vertex cover
# of size <=8 would leave a red K10. Thus every prefix is a Dyck prefix.
for h in range(2,18):
    card([V[i] for i in block[:h]],h//2)

# A vertex on the left must see the maxima of both red K9s.
# On the right it must see their minima. In particular A sees all 16
# right vertices plus its nine V contacts, hence has degree exactly 25.
for q in left:
    f.extend([[x(q,B)],[-x(q,A)]])
    for i in block[:-1]:
        f.append([V[i]]+[-V[j] for j in block if i<j<B]+[x(q,i)])
for q in right:
    f.append([x(q,A)])
    for i in block[1:]:
        f.append([-V[i]]+[V[j] for j in block if A<j<i]+[x(q,i)])

# C,D must be on the right, since they see A. They see the entire
# block. Exactly two selectors are enabled by each branch's assumptions.
sel = {q:v("anchor",q) for q in right}
card(sel.values(),2)
for q in right:
    for i in block:
        f.append([-sel[q],x(i,q)])
for q,r in combinations(right,2):
    f.append([-sel[q],-sel[r],x(q,r)])

# At least two anchors have degree 25; A is already one of them.
high = {q:v("high",q) for q in [B]+right}
for q in right:
    f.append([-high[q],sel[q]])
f.append(list(high.values()))

# Enforce 14 <= red degree and total excess over 14 <= 8, i.e.
# maximum blue degree 25 and at least 496 blue edges.
debt = []
for i in range(40):
    red = [-x(i,j) for j in range(40) if i!=j]
    card(red,14,True)
    with ITotalizer(lits=red,ubound=22,top_id=pool.top) as t:
        f.extend(t.cnf.clauses)
        pool.top = t.top_id
        f.append([-t.rhs[22]])
        debt += list(t.rhs[14:22])
        if i==B:
            f.append([-t.rhs[15]])
        if i in sel:
            f.append([-sel[i],-t.rhs[15]])
        if i in high:
            f.append([-high[i],-t.rhs[14]])
card(debt,8)

# Both extrema seen by a wing form a blue pair. Each wing, with C,D
# adjoined, therefore has no clockwise blue path of two edges.
rank = {q:v("wing rank two",q) for q in ext}
for q,r in combinations(ext,2):
    guards = [[]] if (q<A)==(r<A) else [[-sel[q if q in sel else r]]]
    for g in guards:
        f.extend([g+[-x(q,r),-rank[q]],g+[-x(q,r),rank[r]]])

# Stronger mixed-wing implication. For every exterior vertex w there
# is a blue block edge u<v with w seeing u (and one with w seeing v):
# w sees at least one vertex of each class, and the matching covers both.
# Consequently neither universal anchor may START or END any forward
# exterior two-edge path, even one crossing the original linear cut.
for i,j,k in combinations(ext,3):
    for q in (i,k):
        if q in sel:
            f.append([-sel[q],-x(i,j),-x(j,k)])

# Exact blue five-perimeter avoidance in the original order.
for i,j,k in combinations(range(40),3):
    f.append([-x(i,j),-x(j,k),v("two",i,k)])
    f.append([-v("two",i,j),-v("two",j,k),-x(i,k)])

# Exact reflective red avoidance, using interval propagation.
for k in range(1,10):
    for i in range(40-k):
        for j in range(i+k,40):
            for o in (0,1):
                head = [] if k==9 else [v("alt",o,k,i,j)]
                if k<9 and j-i>k:
                    a,b = (i,j-1) if o==0 else (i+1,j)
                    f.append([-v("alt",o,k,a,b)]+head)
                body = [x(i,j)]
                if k>1:
                    a,b = (i+1,j) if o==0 else (i,j-1)
                    body.append(-v("alt",1-o,k-1,a,b))
                f.append(body+head)

def certify(model):
    yes = set(z for z in model if z>0)
    rows = [sum(1<<j for j in range(40) if i!=j and x(i,j) in yes)
            for i in range(40)]
    def blue(i,j):
        return (rows[i]>>j)&1
    @lru_cache(None)
    def count(k,i,j,o):
        if blue(i,j) or j-i<k:
            return 0
        if k==1:
            return 1
        return sum(count(k-1,t,j,1) if o==0 else count(k-1,i,t,0)
                   for t in range(i+1,j))
    I,R = [sum(count(9,i,j,o) for i,j in combinations(range(40),2))
           for o in (0,1)]
    C = sum(all(blue(q[h],q[(h+1)%5]) for h in range(5))
            for q in combinations(range(40),5))
    print("full blue rows (bit j means blue to j):",rows,flush=True)
    print("independent exact (I,R,C):",(I,R,C),flush=True)
    assert (I,R,C)==(0,0,0)

print("full CNF variables / clauses:",pool.top,len(f),flush=True)
todo = sorted(combinations(right,2),key=lambda p:(p[1]-p[0],p))
excluded = set()
with Solver(name="g4",bootstrap_with=f) as s:
    for budget in (120,600,2500,10000):
        pending = []
        attempted = 0
        for n,(c,d) in enumerate(todo):
            if monotonic()-start>245:
                pending.extend(todo[n:])
                break
            s.conf_budget(budget)
            ans = s.solve_limited(assumptions=[sel[c],sel[d]])
            attempted += 1
            if ans is True:
                print("full completion, anchors",(A,B,c,d),flush=True)
                certify(s.get_model())
                raise SystemExit
            if ans is False:
                excluded.add((c,d))
            else:
                pending.append((c,d))
        todo = pending
        print("budget",budget,"attempted",attempted,"cumulative UNSAT",
              len(excluded),"unresolved",len(todo),flush=True)
        if not todo or monotonic()-start>245:
            break
print("exact full-completion exclusions (C -> list of D):",
      {c:sorted(d for a,d in excluded if a==c) for c in right
       if any(a==c for a,d in excluded)})
print("remaining by separation:",sorted(Counter(d-c for c,d in todo).items()))
```
