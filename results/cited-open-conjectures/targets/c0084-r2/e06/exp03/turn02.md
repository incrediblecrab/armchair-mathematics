```python
from collections import Counter, deque
from functools import cache

E = (1, 1, 1)
S = (0, 1, 2)
AB, BC, AC = (0, 1), (1, 2), (0, 2)
suffix = {AC: AC, AB: AB * 3}

@cache
def step(u, i):
    p, q, r = u
    if i == 0:
        return -p, q + 3*p, r
    if i == 1:
        return p + q, -q, r + q
    return p, q + 3*r, -r

def act(u, word):
    for i in word:
        u = step(u, i)
    return u

@cache
def red(u):
    if u == E:
        return ()
    i = next(i for i in S if u[i] < 0)
    return red(step(u, i)) + (i,)

def letters(word):
    return ''.join('abc'[i] for i in word) or 'e'

def name(u):
    return letters(red(u))

def ball(n):
    layer = {E}
    seen = set(layer)
    for _ in range(n):
        layer = {step(u, i) for u in layer for i in S if u[i] > 0}
        seen.update(layer)
    return sorted(seen, key=lambda u: (len(red(u)), red(u)))

def maximal(u, J):
    return all(u[i] < 0 for i in J)

def residual(u, word):
    for i in reversed(word):
        if u[i] < 0:
            u = step(u, i)
    return u

def transition(state, i):
    return tuple(step(u, i) if u[i] < 0 else u for u in state)

def accepted_mask(state):
    if state[0] != E or state[1] != E:
        return -1
    return sum(1 << j for j, u in enumerate(state[2:]) if u == E)

# The first two residuals must reach e. Record exactly which of the
# next-level elements can also have reached e at that moment or later.
# A nontrivial transition strictly decreases the sum of residual lengths.
@cache
def profile(state):
    m = accepted_mask(state)
    result = 0 if m < 0 else 1 << m
    if all(u == E for u in state[2:]):
        # A long enough prefix contains reduced subwords for both maxima.
        return 1 << ((1 << (len(state)-2)) - 1)
    for i in S:
        child = transition(state, i)
        if child != state:
            result |= profile(child)
    return result

def shortest_realization(state, target, J):
    queue = deque([(state, ())])
    seen = {state}
    while queue:
        s, scan = queue.popleft()
        if accepted_mask(s) == target:
            word = scan[::-1] + suffix[J]
            # The Demazure product realizes the entire subword ideal of
            # this possibly nonreduced word; its suffix makes it J-maximal.
            w = E
            for i in word:
                if w[i] > 0:
                    w = step(w, i)
            assert maximal(w, J)
            return w
        for i in S:
            child = transition(s, i)
            if child not in seen and profile(child) & (1 << target):
                seen.add(child)
                queue.append((child, scan + (i,)))
    raise AssertionError("unrealized profile")

groups = {}
for P in (AB, BC):
    for g in ball(3):
        if any(g[i] < 0 for i in P):
            continue
        G = red(g)
        gen = frozenset(act(E, G+(i,)+G[::-1]) for i in P)
        if any(len(red(t)) > 1 for t in gen):
            groups.setdefault(gen, (P, G))

def alternating(P, j, k):
    return tuple(P[(j+t) % 2] for t in range(k))

total = Counter()
hidden = Counter()
hidden_starts = Counter()
examples = {}
mins = ball(5)

for P, G in groups.values():
    hs = [tuple(dict.fromkeys(act(E, G+alternating(P,j,k)+G[::-1])
                              for j in (0,1))) for k in range(7)]
    for x0 in mins:
        levels = [tuple(act(h, red(x0)) for h in lev) for lev in hs]
        if any(len(red(u)) <= len(red(x0)) for lev in levels[1:] for u in lev):
            continue
        assert list(map(len, levels)) == [1,2,2,2,2,2,1]
        for J in (AC, AB):
            for k in (3,4,5):
                maxima, nxt = levels[k], levels[k+1]
                tested = maxima + nxt
                state = tuple(residual(u, suffix[J]) for u in tested)
                prof = profile(state)
                masks = tuple(m for m in range(1 << len(nxt)) if prof & (1 << m))
                assert ((1 << len(nxt))-1) in masks
                total[J,k,masks] += 1
                starts = [u for u in levels[k-2] if maximal(u,J)]
                if not starts or any(maximal(y,J) for y in levels[k-1]):
                    continue
                hidden[J,k,masks] += 1
                hidden_starts[J,k,masks] += len(starts)
                # Retain shortest illustrative configuration of each profile.
                key = (J,k,masks)
                score = (len(red(x0)), len(G), tuple(len(red(u)) for u in maxima))
                if key not in examples or score < examples[key][0]:
                    examples[key] = (score, P, G, x0, starts, levels[k-1], tested, state)

print("Unbounded tops w in M_J; bit 0/1 of an extension mask means the first/second")
print("level-(k+1) endpoint lies below w. Mask 0 alone certifies an exact cut when attained.")
print("J k | masks attainable above both maxima : (#cosets, #jointly hidden cosets, #jointly hidden starts)")
for J in (AC, AB):
    for k in (3,4,5):
        d = {m: (n, hidden[J,k,m], hidden_starts[J,k,m])
             for (j,h,m), n in total.items() if j == J and h == k}
        print(letters(J), k, sorted(d.items()))
print("Distinct residual tuples evaluated:", profile.cache_info().currsize)

for (J,k,masks), (_,P,G,x0,starts,endpoints,tested,state) in sorted(examples.items()):
    representatives = {}
    for mask in masks:
        w = shortest_realization(state, mask, J)
        hits = [residual(u, red(w)) == E for u in tested]
        assert all(hits[:2])
        assert sum(1 << j for j,b in enumerate(hits[2:]) if b) == mask
        representatives[mask] = (name(w), len(red(w)))
    print(dict(J=letters(J), k=k, P=letters(P), g=letters(G), x0=name(x0),
               starts=list(map(name,starts)), hidden=list(map(name,endpoints)),
               maxima=list(map(name,tested[:2])), next_level=list(map(name,tested[2:])),
               projected_maxima=list(map(name,state[:2])), projected_next=list(map(name,state[2:])),
               shortest_top_by_extension_mask=representatives))
```
