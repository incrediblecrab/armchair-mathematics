```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Branch: exactly 16 seats in a non-wrapping anchor gap, all occupied by
# three-contact outsiders. Each flank is missed eight times (nine would
# give a red K10). Thus the block consists of two red K9s, not necessarily
# consecutive or separated. No interleaving of their vertices is fixed.
#
# Denote the flanks A,B and the other anchors C,D. Every vertex before A
# sees the maxima of BOTH K9s in blue: a red edge to either maximum extends
# the corresponding K9 to a red alternating P10. The two maxima are blue
# adjacent (one is B and the other sees B). Symmetrically every vertex
# after B sees both blue-adjacent minima. C,D see all 18 block vertices.
#
# In each wing, adjoin C,D, removing duplicates. In cyclic order starting
# after the block, this whole set lies on one arc of its blue extremal
# pair. A forward blue path of TWO edges would close a blue C5. Give its
# vertices ranks 1,2. The two wing rankings agree at C,D because CD is
# blue and C,D occur in the same relative cyclic order in both wings.
#
# Test these implications jointly, with all avoidance constraints on the
# 24 retained vertices, the four anchor degrees, and the deficit budget.
# An UNSAT projection excludes every interleaving; SAT is NOT a completion.
start = monotonic()
deadline = start + 245
total = Counter()
first = {}
for left in range(12):
    # Reflection sends left to 22-left. At left=11 also quotient C,D.
    A, B = left, left+1
    E = list(range(A)) + list(range(B+1, 24))
    layouts = [(c,d) for c,d in combinations(E,2)
               if left != 11 or (c,d) <= (23-d,23-c)]
    counts = Counter()
    todo = []
    for c,d in layouts:
        # A,B already miss 8 block vertices each; each needs at least 6
        # more red neighbors. The other anchors cannot contribute.
        if left - sum(v<A for v in (c,d)) < 6 or \
           22-left - sum(v>B for v in (c,d)) < 6:
            counts["flank degree excluded"] += 1
        else:
            todo.append((c,d))
    if not todo:
        total.update(counts)
        print("left",left,dict(counts),flush=True)
        continue
    pool = IDPool()
    f = []
    def var(*key):
        return pool.id(key)
    def x(i,j):
        return var("blue",min(i,j),max(i,j))
    def card(lits,bound,atleast=False,guard=()):
        lits = list(lits)
        if (atleast and bound <= 0) or (not atleast and bound >= len(lits)):
            return
        if (atleast and bound > len(lits)) or (not atleast and bound < 0):
            f.append(list(guard))
            return
        op = CardEnc.atleast if atleast else CardEnc.atmost
        enc = op(lits=lits,bound=bound,vpool=pool,encoding=EncType.seqcounter)
        f.extend(list(guard)+cl for cl in enc.clauses)
    sel = {v:var("other anchor",v) for v in E}
    hi = {v:var("degree 25",v) for v in range(24)}
    rank = {v:var("rank two",v) for v in E}
    card(sel.values(),2)
    card(hi.values(),2,True)
    f.append([x(A,B)])
    for v in E:
        f += [[-hi[v],sel[v]],[-sel[v],x(v,A)],[-sel[v],x(v,B)]]
        f.append([x(v,B) if v<A else x(v,A)])
        row = [x(v,w) for w in E if w!=v]
        # Exactly 18 blue neighbors in the block for each selected v.
        card(row,7,guard=[-sel[v]])
        card(row,6,True,[-sel[v]])
        card(row,7,True,[-hi[v]])
    for z in (A,B):
        reds = [-x(z,v) for v in E]
        card(reds,6,True)
        card(reds,7)
        card(reds,6,guard=[-hi[z]])
    # Actual delta is at least red_degree_on_24 - 14, plus eight omitted
    # red neighbors for A,B. The threshold flags can only understate
    # nothing: each crossed threshold forces its own unit of deficit.
    debt = []
    for v in range(24):
        r = [-x(v,w) for w in range(24) if v!=w]
        base = 6 if v in (A,B) else 14
        limit = 1 if v in (A,B) else 8
        for j in range(1,limit+1):
            t = var("deficit at least",v,j)
            debt.append(t)
            card(r,base+j-1,guard=[t])
        card(r,base+limit)
    card(debt,8)
    circ = [v for v in E if v>B] + [v for v in E if v<A]
    for v,w in combinations(circ,2):
        e = x(v,w)
        f.append([-sel[v],-sel[w],e])
        guards = [[]] if (v<A)==(w<A) else [[-sel[v]],[-sel[w]]]
        for g in guards:
            f.extend([g+[-e,-rank[v]],g+[-e,rank[w]]])

    # Exact red avoidance on the retained LINEAR order. L(i,j,k) means a
    # path of k edges starting at i within [i,j]; R starts at j. Keep
    # forward implications only, and forbid both states for k=9.
    for k in range(1,10):
        for i in range(24-k):
            for j in range(i+k,24):
                for o in (0,1):
                    head = [] if k==9 else [var("path",o,k,i,j)]
                    if k<9 and j-i>k:
                        a,b = (i,j-1) if o==0 else (i+1,j)
                        f.append([-var("path",o,k,a,b)]+head)
                    body = [x(i,j)]
                    if k>1:
                        a,b = (i+1,j) if o==0 else (i,j-1)
                        body.append(-var("path",1-o,k-1,a,b))
                    f.append(body+head)
    # A sorted five-perimeter splits at its middle vertex into two
    # increasing length-two paths and the extreme edge.
    for i,j,k in combinations(range(24),3):
        f.append([-x(i,j),-x(j,k),var("two",i,k)])
        f.append([-var("two",i,j),-var("two",j,k),-x(i,k)])
    with Solver(name="g4",bootstrap_with=f) as s:
        for c,d in todo:
            if monotonic()>deadline:
                counts["not run"] += 1
                continue
            s.conf_budget(250)
            ans = s.solve_limited(assumptions=[sel[c],sel[d]])
            label = {False:"SAT excluded",True:"projection feasible",None:"budget unknown"}[ans]
            counts[label] += 1
            if label not in first:
                # Translate positions in the projection back to 0,...,39.
                lift = lambda v: v if v<=A else v+16
                first[label] = (left, sorted(map(lift,(A,B,c,d))))
    total.update(counts)
    print("left",left,dict(counts),flush=True)
print("totals up to reflection:",dict(total))
print("first representative physical anchor placements:",first)
print("No projection model is a 40-vertex certificate.")
```
