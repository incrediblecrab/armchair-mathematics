```python
from functools import lru_cache
from itertools import product
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

@lru_cache(None)
def rectangle(x, y):
    return sum((y & ~(1 << i)) << (8*i) for i in bits(x))

def audit(k, w, control):
    # Enumerate cuts in the expansion, including cuts that split twin classes.
    # A failed deletion of fewer than k-1 vertices can always be padded to
    # k-1 while keeping one vertex on either side of the failed cut.
    t0 = monotonic()
    V = range(8)
    cuts = {}
    count = 0
    for s in product(*(range(a+1) for a in w)):
        if sum(s) != k-1:
            continue
        live = [a-b for a,b in zip(w,s)]
        for x in product(*(range(a+1) for a in live)):
            if not any(x) or all(a == b for a,b in zip(x,live)):
                continue
            y = [a-b for a,b in zip(live,x)]
            def mask(z, one=False):
                return sum(1 << i for i,v in enumerate(z) if (v == 1 if one else v > 0))
            c = rectangle(mask(x),mask(y))
            units = rectangle(mask(x,True),mask(y,True))
            cuts[c] = cuts.get(c,0) | units
            count += 1

    # Every k-strong model must hit every crossing rectangle. For each e,
    # one rectangle hit only at e certifies deletion of an individual copy
    # exactly when its crossing multiplicity in that cut is one.
    core = []
    for c in sorted(cuts,key=int.bit_count):
        if not any(c & a == a for a in core):
            core.append(c)
    W = [sum(w[i] for i in bits(m)) for m in range(256)]
    full = rectangle(255,255)
    alternatives = {e:[] for e in bits(full)}
    def degrees(p):
        return ([W[p >> (8*i) & 255] for i in V],
                [sum(w[i] for i in V if p >> (8*i+j) & 1) for j in V])
    def valid(o,d):
        return all(min(a,b) >= k and max(a,b) > k for a,b in zip(o,d))

    for c in sorted(cuts,key=int.bit_count):
        possible = cuts[c]
        for a in core:
            if c & a == a:
                possible &= a
                if not possible:
                    break
        for e in bits(possible):
            forbidden = c ^ (1 << e)
            o,d = degrees(full ^ forbidden)
            i,j = divmod(e,8)
            if o[i] <= k or d[j] <= k or not valid(o,d):
                continue
            if not any(f & forbidden == f for f in alternatives[e]):
                alternatives[e].append(forbidden)

    def verify(rows):
        p = sum(r << (8*i) for i,r in enumerate(rows))
        o,d = degrees(p)
        assert not p & ~full and valid(o,d) and all(c & p for c in cuts)
        heavy = {e for e in bits(p) if o[e//8] > k and d[e%8] > k}
        critical = set()
        for c,units in cuts.items():
            hit = c & p
            if hit.bit_count() == 1 and hit & units:
                critical.add(hit.bit_length()-1)
        bad = sorted(divmod(e,8) for e in heavy-critical)
        return len(bad), bad, sorted(divmod(e,8) for e in heavy & critical)

    clauses, top = [], 0
    def var():
        nonlocal top
        top += 1
        return top
    E = {e:var() for e in bits(full)}
    O,I = [var() for _ in V],[var() for _ in V]
    for i in V:
        clauses.append([O[i],I[i]])
        for m in range(256):
            if m >> i & 1:
                continue
            for high,edges in ((O[i],[E[8*i+j] for j in V if j != i]),
                               (I[i],[E[8*j+i] for j in V if j != i])):
                differ = [-v if m >> j & 1 else v
                          for j,v in zip((j for j in V if j != i),edges)]
                clauses.append(differ + ([] if W[m] < k else [high if W[m] > k else -high]))
    for a in range(7):
        if w[a] != w[a+1]:
            continue
        for left in (1,2,3):
            for right in range(left+1,4):
                clauses.append([(-v if code & bit else v)
                                for code,i in ((left,a),(right,a+1))
                                for v,bit in ((O[i],2),(I[i],1))])
    clauses.extend([[E[e] for e in bits(c)] for c in core])
    switch = var()
    penalty = []
    for e,v in E.items():
        i,j = divmod(e,8)
        b = var()
        penalty.append(b)
        guard = [-v,-O[i],-I[j]]
        if min(w[i],w[j]) > 1:
            clauses.append([-switch]+guard)
        choices = []
        for f in alternatives[e]:
            z = var()
            choices.append(z)
            clauses.extend([[-z,-E[h]] for h in bits(f)])
        clauses.append(guard+[b]+choices)
        clauses.extend([[-b,v],[-b,O[i]],[-b,I[j]]])
    with ITotalizer(lits=penalty,ubound=6,top_id=top) as tot:
        clauses.extend(tot.cnf.clauses)
        rhs = list(tot.rhs)
    print("k",k,"expanded cut profiles, rectangles, minimal rectangles, witness terms:",
          count,len(cuts),len(core),sum(map(len,alternatives.values())),flush=True)
    print("previous optimizer, verified directly from all cuts:",verify(control),flush=True)

    # The unfiltered run tests whether the forest screen changes the numerical
    # progress signal; it uses exactly the same two blow-up families.
    with Solver(name='cadical195',bootstrap_with=clauses) as sat:
        for filtered in (True,False):
            rows = control[:]
            hi,lo = verify(rows)[0],0
            bound = hi-1
            while lo < hi:
                sat.conf_budget(400000)
                answer = sat.solve_limited(assumptions=[switch if filtered else -switch,-rhs[bound]])
                print("filtered",filtered,"bound",bound,"SAT?",answer,flush=True)
                if answer is None:
                    break
                if answer:
                    pos = set(sat.get_model())
                    rows = [sum(1 << j for j in V if j != i and E[8*i+j] in pos) for i in V]
                    hi = verify(rows)[0]
                    assert hi <= bound
                else:
                    lo = bound+1
                bound = (lo+hi-1)//2
            print("audit result",k,"filtered",filtered,"interval",(lo,hi),"rows",rows,
                  "bad/critical heavy",verify(rows)[1:],"seconds",round(monotonic()-t0,2),flush=True)

audit(4,(1,1,1,1,1,2,2,3),[30,37,88,49,74,196,160,31])
audit(5,(1,1,1,1,1,2,3,4),[134,160,74,144,46,131,61,92])
```
