```python
import itertools as it
from collections import Counter

def corner_model(p, q, h, parity):
    # Q is the intersection of the two block suffixes at a maximal used
    # corner. P,T are the two leading blocks restricted to Q. Items in
    # Q outside P union T remain present until the first tail pick.
    P = tuple(range(p))
    T = tuple(range(h)) + tuple(range(p, p+q-h))
    K = p+q-h
    states = list(it.product(it.permutations(P), it.permutations(T)))
    ids = {x:i for i,x in enumerate(states)}
    atoms = {}
    adj = [[] for _ in states]
    def atom(key):
        return atoms.setdefault(key, len(atoms))
    def payoff(state, rem, who):
        rem = set(rem)
        turn = who
        terms = Counter()
        while True:
            ranks = tuple(tuple(x for x in r if x in rem) for r in state)
            if not ranks[turn]:
                # Fixed tail orders, the same SE spectators, and these exact
                # surviving prefix items/orders determine the continuation.
                terms[atom(('tail', who, turn, tuple(sorted(rem)), ranks))] += 1
                return terms
            x = ranks[turn][0]
            if turn == who:
                terms[atom(('item',x))] += 1
            rem.remove(x)
            turn ^= 1
    for i, state in enumerate(states):
        for who in (0,1):
            r,o = state[who],state[1-who]
            for k,(x,y) in enumerate(zip(r,r[1:])):
                if min(x,y) >= h or x > y:
                    continue
                j = min(o.index(z) for z in (x,y) if z in o)
                rem = tuple(a for a in range(K) if a not in r[:k] and a not in o[:j])
                # For an allocation change the next opponent pick must take
                # one swapped item in at least one trace. All items above the
                # earlier pair member in either report are therefore gone;
                # no item below both thresholds could yet have been picked.
                if (12-len(rem)-parity)%2 != who:
                    continue
                ns = list(state)
                ns[who] = r[:k]+(y,x)+r[k+2:]
                ns = tuple(ns)
                gain = payoff(ns,rem,who)
                gain.subtract(payoff(state,rem,who))
                sig = tuple(sorted((a,b) for a,b in gain.items() if b))
                if not sig:
                    continue
                neg = tuple((a,-b) for a,b in sig)
                adj[i].append((ids[ns],who,sig,k))
                adj[ids[ns]].append((i,who,neg,k))
    return states, adj

def cycles(adj):
    for root in range(len(adj)):
        path, seen = [], {root}
        def walk(i):
            for e in adj[i]:
                j = e[0]
                if j == root:
                    if len(path) >= 3:
                        yield tuple(path+[e])
                elif j > root and j not in seen and len(path) < 7:
                    seen.add(j)
                    path.append(e)
                    yield from walk(j)
                    path.pop()
                    seen.remove(j)
        yield from walk(root)

def zero_subset(es):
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

ledger, undecided, examples = Counter(), Counter(), []
for p,q in it.product(range(1,5),repeat=2):
    if p+q > 6:
        continue
    for h in range(1,min(p,q)+1):
        for parity in (0,1):
            states,adj = corner_model(p,q,h,parity)
            ledger['models'] += 1
            ledger['states'] += len(states)
            ledger['undirected edges'] += sum(map(len,adj))//2
            for cyc in cycles(adj):
                n = len(cyc)
                ledger[n,'simple directed'] += 1
                if any(zero_subset([e[2] for e in cyc if e[1]==i]) for i in (0,1)):
                    ledger[n,'zero subset'] += 1
                else:
                    ledger[n,'undecided'] += 1
                    undecided[p,q,h,parity,n] += 1
                    if len(examples)<4:
                        examples.append(((p,q,h,parity),states[cyc[-1][0]],[(e[1],e[3]) for e in cyc]))
print("Maximal-corner projected necessary-condition census:",dict(ledger))
print("Undecided by (row prefix size,column prefix size,intersection,SE parity,length):",dict(undecided))
print("First undecided projected cycles (not full RR witnesses):",examples)
```
