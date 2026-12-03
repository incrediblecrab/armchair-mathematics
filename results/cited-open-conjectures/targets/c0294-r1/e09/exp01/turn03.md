```python
from itertools import combinations_with_replacement
from math import comb
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4

W = (0, 1, 4, 11)
profiles = [(4,) + x for x in combinations_with_replacement(range(-3, 3), 14)
            if sum(x) == -4 and sum(W[abs(i)] for i in x) <= 14]
assert len(profiles) == 24

# Independently test the two numerical obstructions arising from cycle factors.
# A Hall witness has sets A,B with no A->B arc and |A|+|B|=16.
# I=A&B is independent, h=|I|, and exactly h-1 vertices lie outside A|B.
# Q is the smaller of A-B and B-A. In the appropriate orientation all arcs
# across Q point outward except possibly those to the h-1 outside vertices.
hall = []
for h in (1, 2, 3):
    for q in range(9-h):
        for sign in (-1, 1):
            for x in profiles:
                y = sorted((sign*i for i in x), reverse=True)
                # Every Q vertex has indegree <= q-1+h-1, every I vertex
                # indegree <= q+h-1. Putting the q largest scores in Q
                # maximizes its total and respects the stronger Q threshold.
                if q and y[q-1] < 6-(q+h-2):
                    continue
                if y[q+h-1] < 6-(q+h-1):
                    continue
                missing = min(2*q, 10)
                if 2*sum(y[:q]) >= q*(15-q)-missing-2*q*(h-1):
                    hall.append((h,q,sign,x))
print("Hall relaxation survivors:", len(hall), flush=True)

# For a cut between unions of factor cycles, the number of crossing
# nonedges is m=sum n_i(3-n_i). If each backwards arc injects into a
# crossing nonedge, then 2|sum_Q x| >= q(15-q)-3m.
for q in range(3, 8):
    m = max(sum(n*(3-n) for n in ns)
            for ns in combinations_with_replacement(range(4),5) if sum(ns)==q)
    attained = max(sum(sorted((s*i for i in x),reverse=True)[:q])
                   for s in (-1,1) for x in profiles)
    print("cut size, max missing, required doubled score, available doubled score:",
          q,m,q*(15-q)-3*m,2*attained, flush=True)

# Direct subset-path CNF, without either structural obstruction assumed.
# Split the 14-vertex path at its middle arc. Positive state literals are
# forced by every realizable path; conversely exact reachability is always
# a valid assignment to the propagation clauses.
def trial(b):
    begin = monotonic()
    pool = IDPool()
    with Glucose4() as sat:
        add = sat.add_clause
        V = range(1,15)
        I = {3,b}
        O = set(range(3,15))-I
        edge = {}
        for u in V:
            for v in range(u+1,15):
                if u//3 != v//3:
                    e = pool.id()
                    edge[u,v],edge[v,u] = e,-e
        def thresholds(lits):
            prev = []
            for lit in lits:
                curr = [pool.id() for _ in range(len(prev)+1)]
                add([-lit,curr[0]])
                for j,p in enumerate(prev):
                    add([-p,curr[j]])
                    add([-p,-lit,curr[j+1]])
                prev = curr
            return prev
        paid = []
        for u in V:
            row = [edge[u,v] for v in V if (u,v) in edge]
            for outgoing in (True,False):
                fixed = int(u in (I if outgoing else O))
                ts = thresholds(row if outgoing else [-e for e in row])
                for j,inc in enumerate((1,3,7),1):
                    paid.extend([ts[6+j-fixed-1]]*inc)
                limit = 8 if outgoing else 9
                add([-ts[limit-fixed]])
        cost = CardEnc.atmost(lits=paid,bound=14,vpool=pool,encoding=EncType.seqcounter)
        for c in cost.clauses:
            add(c)
        full = (1<<14)-1
        bit = {u:1<<(u-1) for u in V}
        def half(starts,opposite,backwards):
            st = {}
            startmask = sum(bit[u] for u in starts)
            endmask = sum(bit[u] for u in opposite)
            for mask in range(1,full):
                size = mask.bit_count()
                if size>7 or not mask&startmask or not (full^mask)&endmask:
                    continue
                for u in V:
                    if not mask&bit[u]:
                        continue
                    if size==1:
                        z=pool.id()
                        st[mask,u]=z
                        add([z])
                        continue
                    small = mask^bit[u]
                    for v in V:
                        p = st.get((small,v))
                        e = edge.get((u,v) if backwards else (v,u))
                        if p is None or e is None:
                            continue
                        if (mask,u) not in st:
                            st[mask,u]=pool.id()
                        add([-p,-e,st[mask,u]])
            return st
        pre = half(O,I,False)
        suf = half(I,O,True)
        bridges = 0
        for (m,u),p in pre.items():
            if m.bit_count()!=7:
                continue
            for v in V:
                t = suf.get((full^m,v))
                e = edge.get((u,v))
                if t is not None and e is not None:
                    add([-p,-t,-e])
                    bridges += 1
        print("root in-neighbors",sorted(I),"states",len(pre),len(suf),
              "bridge clauses",bridges,"vars",pool.top,"solver clauses",sat.nof_clauses(),
              flush=True)
        sat.conf_budget(300)
        result = sat.solve_limited()
        print("bounded direct solve:",result,"conflicts:",sat.accum_stats()["conflicts"],
              "seconds:",round(monotonic()-begin,2),flush=True)
        if result is True:
            model = set(sat.get_model())
            out = [[v for v in V if edge.get((u,v)) in model] + ([0] if u in I else [])
                   for u in V]
            print("SAT orientation, out-neighbor lists from vertex 0 onwards:",[sorted(O)]+out)
for b in (4,6):
    trial(b)
```
