```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from random import Random
from hashlib import sha256
from pysat.solvers import Glucose3

class CNF:
    def __init__(self):
        self.n = 1
        self.cl = [[1]]
        self.cache = {}
    def var(self):
        self.n += 1
        return self.n
    def AND(self, xs):
        a = frozenset(xs)
        if -1 in a or any(-x in a for x in a):
            return -1
        a = a - {1}
        if not a:
            return 1
        if len(a) == 1:
            return next(iter(a))
        if a not in self.cache:
            z = self.var()
            self.cl.extend([[-z, x] for x in sorted(a)])
            self.cl.append([z] + sorted(-x for x in a))
            self.cache[a] = z
        return self.cache[a]
    def OR(self, xs):
        return -self.AND(-x for x in xs)
    def require(self, x):
        self.cl.append([x])

def layout(word):
    k = max(word)
    c = [0] + [1 << (x-1) if x else 0 for x in word] + [0]
    n = len(c)
    full = (1 << k)-1
    bits = [1 << i for i in range(k)]
    first = {b:c.index(b) for b in bits}
    last = {b:n-1-c[::-1].index(b) for b in bits}
    base, U = [], []
    for v in range(n):
        b = c[v] | sum(i for i in bits if last[i] <= v)
        active = sum(i for i in bits if first[i] < v < last[i])
        base.append(b)
        U.append(tuple(b | h for h in range(full+1) if not h & ~active))
    return c, n, full, base, U

# Once a past-only color has been missed, every continuation wins for Adam.
# Such histories leave the normalized product permanently (image = -1).
class ArenaSearch:
    def __init__(self, word):
        self.c, self.n, self.full, self.base, self.U = layout(word)
        c,n,F,B,U = self.c,self.n,self.full,self.base,self.U
        f = self.f = CNF()
        A,O = f.AND,f.OR
        self.e = e = {(v,w):f.var() for v in range(n) for w in range(v+1,n)}
        self.ad = ad = [f.var() for v in range(n-1)] + [-1]
        self.image = im = {}
        for v,w in e:
            for h in U[v]:
                g = h | c[w]
                im[v,w,h] = -1 if B[w] & ~g else g
                assert im[v,w,h] == -1 or g in U[w]
        W = {}
        use = {}
        for v in reversed(range(n)):
            ws = list(range(n-1,v,-1))
            if ws:
                f.require(O(e[v,w] for w in ws))
            for h in U[v]:
                if h == F:
                    W[v,h] = -1
                    continue
                good = [(w, W.get((w,im[v,w,h]),1)) for w in ws]
                winA = O(A([e[v,w],g]) for w,g in good)
                winE = A(O([-e[v,w],g]) for w,g in good)
                W[v,h] = A([O([-ad[v],winA]), O([ad[v],winE])])
                # One particular unrestricted winning policy: last-numbered good edge.
                before = -1
                for w,g in good:
                    use[v,w,h] = A([e[v,w], O([-ad[v], A([g,-before])])])
                    before = O([before,A([e[v,w],g])])
        f.require(W[0,0])

        inc = {(v,h):[] for v in range(n) for h in U[v]}
        inc[0,0].append(1)
        P = {}
        for v in range(n):
            for h in U[v]:
                P[v,h] = O(inc[v,h])
                if h == F:
                    continue
                for w in range(v+1,n):
                    g = im[v,w,h]
                    if g != -1:
                        inc[w,g].append(A([P[v,h],use[v,w,h]]))

        def three_maxima(v, table):
            hs = U[v]
            if len(hs) < 8:
                return -1
            mx = {h:A([table[v,h]] + [-table[v,j] for j in hs
                                      if j != h and (j & h) == h]) for h in hs}
            return O(A([mx[a],mx[b],mx[d]]) for a,b,d in combinations(hs,3)
                     if (a&b) not in (a,b) and (a&d) not in (a,d)
                     and (b&d) not in (b,d))

        # Sound necessary condition, not a local-conflict requirement:
        # In a suffix where every W has <=2 maximal masks, store a dominating
        # maximal W mask. Outside it, store a dominating maximal P mask and
        # follow its canonical policy. Successors of P representatives are in P
        # (or permanently safe); successors under winning moves are in W.
        # Thus a witness needs a P-wide vertex reaching a W-wide vertex.
        badsuffix = {}
        for v in reversed(range(n)):
            badsuffix[v] = O([three_maxima(v,W)] +
                             [A([e[v,w],badsuffix[w]]) for w in range(v+1,n)])
        f.require(O(A([three_maxima(v,P),badsuffix[v]]) for v in range(n)))
        self.s = Glucose3(bootstrap_with=f.cl)
        self.sent = len(f.cl)

    def cut(self, D, owner, pick, upd, safe):
        f,n,U,im = self.f,self.n,self.U,self.image
        A,O,e,ad = f.AND,f.OR,self.e,self.ad
        # Extend the actual controller, including its values on absent edges.
        # The chosen successor comes first in each Adam priority order.
        fail = {}
        for v in reversed(range(n)):
            for q in (0,1):
                order = sorted(range(v+1,n),
                               key=lambda w:(w != pick.get((v,q)), -w))
                prior = -1
                allowed = {}
                for w in order:
                    allowed[w] = A([e[v,w], O([-ad[v],-prior])])
                    prior = O([prior,e[v,w]])
                for h in U[v]:
                    if h == self.full:
                        fail[v,q,h] = 1
                    else:
                        fail[v,q,h] = O(A([allowed[w],
                                           fail.get((w,upd.get((v,w,q),q),
                                                     im[v,w,h]),-1)])
                                        for w in order)
        f.require(fail[0,0,0])

        # Stronger additional cut: reuse the winning mask invariant while
        # allowing *different* moves and edge maps if they preserve it.
        ok = {}
        for v in reversed(range(n)):
            for q in (0,1):
                good = {}
                for w in range(v+1,n):
                    image = {im[v,w,h] for h in safe[v,q]} - {-1}
                    good[w] = (1 if not image else
                               O(ok[w,t] for t in (0,1) if image <= safe[w,t]))
                ok[v,q] = (1 if not safe[v,q] else
                           A([O([-ad[v], O(A([e[v,w],g]) for w,g in good.items())]),
                              O([ad[v], A(O([-e[v,w],g]) for w,g in good.items())])]))
        assert 0 in safe[0,0]
        f.require(-ok[0,0])
        self.s.append_formula(f.cl[self.sent:])
        self.sent = len(f.cl)

def controller(a,D,owner):
    f = CNF()
    n,F,U,im = a.n,a.full,a.U,a.image
    R = {(v,q,h):f.var() for v in range(n) for q in (0,1) for h in U[v]}
    f.require(R[0,0,0])
    for (v,q,h),x in R.items():
        if h == F:
            f.require(-x)
    sel,upd = {},{}
    for v in range(n-1):
        for q in (0,1):
            if owner[v] and len(D[v]) > 1:
                choices = [f.var() for w in D[v]]
                f.cl.append(choices)
                f.cl.extend([[-i,-j] for i,j in combinations(choices,2)])
                sel.update({(v,w,q):x for w,x in zip(D[v],choices)})
            for w in D[v]:
                b = upd[v,w,q] = f.var()
                edge = sel.get((v,w,q),1)
                for h in U[v]:
                    g = im[v,w,h]
                    if g != -1:
                        pre = [-R[v,q,h],-edge]
                        f.cl += [pre + [b,R[w,0,g]], pre + [-b,R[w,1,g]]]
    with Glucose3(bootstrap_with=f.cl) as s:
        if not s.solve():
            return None,f.cl
        model = set(s.get_model())
    pick = {(v,q):next(w for w in D[v] if sel.get((v,w,q),1) in model)
            for v in range(n-1) for q in (0,1)}
    bit = {key:int(x in model) for key,x in upd.items()}
    # Independent replay on ordinary visited masks, with no normalization.
    safe = {}
    for v in reversed(range(n)):
        for q in (0,1):
            ws = [pick[v,q]] if owner[v] and D[v] else D[v]
            safe[v,q] = {h for h in range(F) if all(
                (h | a.c[w]) in safe[w,bit[v,w,q]] for w in ws)}
    assert 0 in safe[0,0]
    return (pick,bit,{key:hs.intersection(U[key[0]]) for key,hs in safe.items()}),None

def replay_drup(cnf):
    with Glucose3(bootstrap_with=cnf,with_proof=True) as s:
        assert not s.solve()
        proof = s.get_proof() or []
    db = [frozenset(c) for c in cnf]
    adds = 0
    for line in proof + ["0"]:
        if line.startswith("d"):
            continue  # Retaining a deleted clause is sound for RUP.
        clause = frozenset(map(int,line.split()[:-1]))
        assigned = {-x for x in clause}
        conflict = any(-x in assigned for x in assigned)
        while not conflict:
            change = False
            for d in db:
                if d & assigned:
                    continue
                rest = [x for x in d if -x not in assigned]
                if not rest:
                    conflict = True
                    break
                if len(rest) == 1:
                    assigned.add(rest[0])
                    change = True
            if not change:
                break
        assert conflict, ("not RUP",adds,line)
        db.append(clause)
        adds += 1
    return adds,sha256("\n".join(proof).encode()).hexdigest()

def search(word,deadline):
    a = ArenaSearch(word)
    count = 0
    try:
        while monotonic() < deadline:
            a.s.conf_budget(180)
            ans = a.s.solve_limited()
            if ans is None:
                continue
            if not ans:
                return "exhausted",count
            m = set(a.s.get_model())
            D = [[w for w in range(v+1,a.n) if a.e[v,w] in m] for v in range(a.n)]
            owner = [x in m for x in a.ad]
            owner[-1] = False
            # Ordinary, unrestricted backward induction. Store the winning moves.
            win,policy = {},{}
            for v in reversed(range(a.n)):
                for h in range(a.full+1):
                    gs = [w for w in D[v] if win[w,h | a.c[w]]]
                    win[v,h] = h != a.full and (not D[v] or
                        (bool(gs) if owner[v] else len(gs) == len(D[v])))
                    if owner[v] and win[v,h]:
                        policy[v,h] = gs[0]
            assert win[0,0]
            result,cnf = controller(a,D,owner)
            count += 1
            if result is None:
                print("CANDIDATE: interior word",word,"successors",D,
                      "(last vertex has its self-loop), Adam",
                      [v for v in range(a.n) if owner[v]],
                      "winning (vertex,post-visit mask):move",policy,flush=True)
                print("Independent DRUP replay: additions including empty clause, proof SHA256",
                      replay_drup(cnf),flush=True)
                return "WITNESS",count
            a.cut(D,owner,*result)
        return "timeout",count
    finally:
        a.s.delete()

def words(k,r):
    def rec(seq,counts):
        if len(seq)==2*k:
            yield seq
        else:
            for x in range(min(len(counts)+1,k)):
                if x == len(counts):
                    yield from rec(seq+(x+1,),counts+(1,))
                elif counts[x] == 1:
                    yield from rec(seq+(x+1,),counts[:x]+(2,)+counts[x+1:])
    for seq in rec((),()):
        for blanks in combinations(range(2*k+r),r):
            it = iter(seq)
            yield tuple(0 if i in blanks else next(it) for i in range(2*k+r))

def main():
    start = monotonic()
    rng = Random(260304)
    for k,r,end in [(3,0,4),(3,1,18),(4,0,74),(3,2,115),(4,1,194),(4,2,269)]:
        ws = list(words(k,r))
        hard = [w for w in ws if any(len(u)>=8 for u in layout(w)[-1])]
        rng.shuffle(hard)
        stats = Counter()
        ct = 0
        incomplete_examples = []
        for i,w in enumerate(hard):
            now = monotonic()
            if now >= start+end:
                break
            cap = 2.0 if r == 0 else 1.15
            status,n = search(w,min(now+cap,start+end))
            stats[status] += 1
            ct += n
            if status == "timeout" and len(incomplete_examples)<3:
                incomplete_examples.append(w)
            if status=="WITNESS":
                return
        print(dict(k=k,extra_internal_uncolored=r,total_orders=len(ws),
                   exhausted_width_at_most_two=len(ws)-len(hard),
                   exhausted_CEGIS=stats["exhausted"],timeout=stats["timeout"],
                   unattempted=len(hard)-sum(stats.values()),checked_arenas=ct,
                   timeout_word_examples=incomplete_examples,
                   elapsed=round(monotonic()-start,2)),flush=True)
main()
```
