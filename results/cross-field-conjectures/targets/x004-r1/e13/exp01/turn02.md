```python
from pathlib import Path
from collections import Counter
import itertools as it

work = Path("/tmp/irr10_4z0fxfwd")
src = r'''
import itertools as it
from collections import Counter

# Partition each entry ranking into its connected blocks of used cuts,
# including each unused singleton. Block memberships never change.
# A row move has corner (its block, earlier opponent block of the pair);
# define column corners symmetrically. Choose a product-order maximal
# used corner (b,c). Restrict both reports to Q={row>=b,column>=c}.
# An edge changes the restricted orders iff its corner is >=(b,c),
# hence exactly when its corner equals (b,c). Those edges project to a
# nonempty closed walk. Their respective movers' blocks become prefixes
# P and T of Q. Each swapped pair contains an item of P intersect T.
#
# A disconnected block outside the chosen mover blocks uses >=2 moves,
# so the projected walk has length <=8. The two chosen block sizes sum
# to <=6: each nonsingleton has size 1+#cuts, and at least one of the
# <=5 used cuts is outside. Each size is <=4 for the specified splits.
# Items strictly southeast of (b,c) are below both prefixes. They are
# not deleted from the RR computation: unknown tail payoffs get symbols.

def model(p,q,h,tailpar):
    P = tuple(range(p))
    T = tuple(range(h)) + tuple(range(p,p+q-h))
    K = p+q-h
    states = list(it.product(it.permutations(P),it.permutations(T)))
    ids = {x:i for i,x in enumerate(states)}
    atoms = {}
    adj = [[] for _ in states]
    def atom(key):
        if key not in atoms:
            atoms[key] = len(atoms)
        return atoms[key]
    def evaluate(state, rem, mover):
        # Start at the forced first differing turn. Until a pick comes
        # from a tail, its item is known exactly. At that point intern
        # the entire residual subproblem. Both tails in Q are fixed
        # throughout this projected walk; all SE spectators still remain.
        s = list(rem)
        choices = Counter()
        turn = mover
        while True:
            ranks = tuple(tuple(x for x in r if x in s) for r in state)
            if not ranks[turn]:
                if s:
                    choices[atom(('tail',mover,turn,tuple(s),ranks))] += 1
                else:
                    # Only SE spectators remain, with both orders fixed.
                    choices[atom(('spectators',mover,turn))] += 1
                return choices
            x = ranks[turn][0]
            if turn == mover:
                choices[atom(('item',x))] += 1
            s.remove(x)
            turn ^= 1
    for i,state in enumerate(states):
        for who in range(2):
            r,o = state[who],state[1-who]
            for k,(x,y) in enumerate(zip(r,r[1:])):
                if min(x,y) >= h or x > y:
                    continue
                otherpos = min(o.index(z) for z in (x,y) if z in o)
                rem = tuple(a for a in range(K) if a not in r[:k] and a not in o[:otherpos])
                # If allocation changes, both items survive until the mover
                # encounters them, and the next opponent pick must take one
                # of the pair in at least one trace (else the mover takes
                # the other item next, and both allocations coincide).
                # Thus precisely Q's SE spectators and 'rem' are present.
                if (12-len(rem)-tailpar)%2 != who:
                    continue
                new = list(state)
                new[who] = r[:k]+(y,x)+r[k+2:]
                new = tuple(new)
                j = ids[new]
                gain = evaluate(new,rem,who)
                gain.subtract(evaluate(state,rem,who))
                sig = tuple(sorted((a,b) for a,b in gain.items() if b))
                if not sig:
                    continue
                opp = tuple((a,-b) for a,b in sig)
                adj[i].append((j,who,sig,opp,k))
                adj[j].append((i,who,opp,sig,k))
    return states,atoms,adj

def cycles(adj):
    # A strictly profitable projected walk would contain a simple cycle.
    # Start it at its least state ID. Reversal is retained.
    for root in range(len(adj)):
        visited = {root}
        path = []
        def visit(i):
            for e in adj[i]:
                j = e[0]
                if j == root:
                    if len(path)>=3:
                        yield tuple(path+[e])
                elif j > root and j not in visited and len(path)<7:
                    visited.add(j)
                    path.append(e)
                    yield from visit(j)
                    path.pop()
                    visited.remove(j)
        yield from visit(root)

def zero_subset(es):
    # Any zero nonempty sum of a mover's gains rules out strict gains.
    sums = {()}
    for sig in es:
        more = set()
        for v in sums:
            a = dict(v)
            for x,b in sig:
                a[x] = a.get(x,0)+b
            w = tuple(sorted((i,b) for i,b in a.items() if b))
            if not w:
                return True
            more.add(w)
        sums.update(more)
    return False
'''
(work/"corner.py").write_text(src)
ns = {}
exec(src,ns)
ledger = Counter()
survivors = []
bydim = Counter()
for p,q in it.product(range(1,5),repeat=2):
    if p+q>6:
        continue
    for h in range(1,min(p,q)+1):
        for t in (0,1):
            states,atoms,adj = ns["model"](p,q,h,t)
            ledger["models"] += 1
            ledger["undirected parity edges"] += sum(map(len,adj))//2
            for cyc in ns["cycles"](adj):
                n = len(cyc)
                ledger[n,"simple directed"] += 1
                gains = [[e[2] for e in cyc if e[1]==i] for i in range(2)]
                if any(ns["zero_subset"](g) for g in gains):
                    ledger[n,"zero subset"] += 1
                else:
                    ledger[n,"undecided"] += 1
                    bydim[p,q,h,t,n] += 1
                    if len(survivors)<4:
                        survivors.append(((p,q,h,t),states[cyc[-1][0]],[(e[1],e[4]) for e in cyc]))
print("Maximal-corner projected necessary-condition census:",dict(ledger))
print("Undecided by (row prefix size,column prefix size,intersection,SE parity,length):",dict(bydim))
print("First undecided projected cycles (not full RR witnesses):",survivors)
```
