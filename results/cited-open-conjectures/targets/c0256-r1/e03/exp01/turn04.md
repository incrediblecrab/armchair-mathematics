```python
from itertools import combinations
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# At least 81 points and at least 9 active steps is a common relaxation
# for o=81,82. Only the normalized odd-anchor case remains.
o, r = 81, 9
K = tuple(k for k in range(1, 64) if k % 8)
def us(k):
    return min(k % 128, -k % 128)
def orbit(S):
    return {tuple(sorted(us(a*k) for k in S)) for a in range(1, 64, 2)}

J = list(range(1, 129))
T = {k: 128+k for k in K}
cnf = [[T[1]]]
top = 192
def fresh():
    global top
    top += 1
    return top

for k in K:
    for j in range(128):
        cnf.append([-T[k], -J[j], -J[(j+k)%128], -J[(j+2*k)%128]])

# Rotate a weight-o mask at a minimum of its cumulative discrepancy.
# Then every length-L prefix has at least ceil(L*o/128) ones. This
# normalization is only for the translation-invariant step relaxation.
cnf.extend([[J[0]], [J[1]]])

def encode_losses(offset, prefix):
    # Split into 42 disjoint triples and two leftover vertices. With 1
    # active, each triple has at most 2 ones. Total loss from 86 is <=5.
    prev = []
    cap = 86-o
    def addbit(bit, limit):
        nonlocal prev
        cur = [fresh() for _ in range(cap+1)]
        cnf.append([-bit, cur[0]])
        for i, v in enumerate(prev):
            cnf.append([-v, cur[i]])
            if i < cap:
                cnf.append([-v, -bit, cur[i+1]])
        cnf.append([-cur[min(cap,limit)]])
        prev = cur
    for i in range(42):
        triple = [J[(offset+3*i+j)%128] for j in range(3)]
        lost1, lost2 = fresh(), fresh()
        for a,b in combinations(triple,2):
            cnf.append([a,b,lost1])
        cnf.append(triple+[lost2])
        limit = ((256-3*o)*(i+1))//128 if prefix else cap
        addbit(lost1, limit)
        addbit(lost2, limit)
    addbit(-J[(offset+126)%128], cap)
    addbit(-J[(offset+127)%128], cap)

for offset in (0,1,2):
    encode_losses(offset, offset == 0)

def bounded(s, ass, budget):
    s.conf_budget(budget)
    return s.solve_limited(assumptions=ass)

start = monotonic()
outer_cnf = CardEnc.equals(K, bound=r, top_id=64,
                           encoding=EncType.seqcounter).clauses + [[1]]
# Restricting to the denser parity coset and thinning to 41 points
# permits at most 3 even steps (turn 1); if all are divisible by 4
# the denser mod-4 coset permits at most 1.
outer_cnf.extend(CardEnc.atmost([k for k in K if not k%2], bound=3,
                                top_id=max(abs(x) for c in outer_cnf for x in c),
                                encoding=EncType.seqcounter).clauses)
with Solver(name="g4", bootstrap_with=outer_cnf) as outer, \
     Solver(name="g4", bootstrap_with=cnf) as inner:
    cuts = set()
    def block(S):
        for c in sorted(orbit(S)-cuts):
            outer.add_clause([-k for k in c])
            cuts.add(c)
    def ask(S, budget):
        return bounded(inner, [T[k] for k in S if k != 1], budget)
    def explain(S, shrink_budget):
        core = {v for v in inner.get_core() or []}
        bad = [k for k in S if k != 1 and T[k] in core]
        i = len(bad)-1
        while i >= 0:
            rest = bad[:i]+bad[i+1:]
            if ask(rest,shrink_budget) is False:
                bad = rest
            i -= 1
        return (1,*bad)

    stats = {True:0,False:0,None:0}
    badpairs = []
    for k in K[1:]:
        ans = ask([k], 2500)
        stats[ans] += 1
        if ans is False:
            badpairs.append(k)
            block((1,k))
    print("normalized pair tests at o=81:", stats, "excluded partners", badpairs,
          "seconds", round(monotonic()-start,2), flush=True)

    rounds = 0
    sizes = {}
    while monotonic()-start < 230:
        if not outer.solve():
            print("UNSAT o>=81, 9 active with an odd anchor; rounds", rounds,
                  "distinct cuts", len(cuts), "cut size histogram", sizes, flush=True)
            break
        model = set(outer.get_model())
        S = tuple(k for k in K if k in model)
        assert 1 in S and len(S)==r
        # Try several odd anchors. Each gives a different dense-prefix
        # coordinate system but tests exactly the same existence question.
        norms = sorted({tuple(sorted(us(pow(a,-1,128)*k) for k in S))
                        for a in S if a%2})
        norms.sort(key=lambda s: sum(s[:5]))
        found = False
        for budget in (800, 10000, 100000):
            for norm in norms:
                ans = ask(norm,budget)
                if ans is False:
                    c = explain(norm,min(350,budget))
                    before = len(cuts)
                    block(c)
                    assert len(cuts)>before and any(set(b)<=set(S) for b in orbit(c))
                    sizes[len(c)] = sizes.get(len(c),0)+1
                    found = True
                    break
                if ans is True:
                    m = set(inner.get_model())
                    mask = [i for i in range(128) if J[i] in m]
                    A = set(mask)
                    active = [k for k in K if not any((j+k)%128 in A and
                              (j+2*k)%128 in A for j in A)]
                    assert len(A)>=o and set(norm)<=set(active)
                    print("FEASIBLE STEP RELAXATION: mask", mask,
                          "all unsigned active steps", active, flush=True)
                    break
            if found or ans is True:
                break
        if not found:
            if ans is not True:
                print("unresolved candidate", S, flush=True)
            break
        rounds += 1
        if rounds%100==0:
            print("round",rounds,"cuts",len(cuts),"sizes",sizes,
                  "seconds",round(monotonic()-start,1), flush=True)
    else:
        print("time limit, not exhaustion; rounds",rounds,"cuts",len(cuts),
              "sizes",sizes, flush=True)
```
