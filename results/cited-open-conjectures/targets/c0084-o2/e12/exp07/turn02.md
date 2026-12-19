```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

S = "abcABC"
def word(s): return tuple(map(S.index, s))
def text(p): return "".join(S[i] for i in p)

cols = (((1,1),), ((0,1),(2,2),(4,2)), ((1,1),),
        ((4,2),), ((1,2),(3,1),(5,1)), ((4,2),))
E = (1,)*6
states, ids, moves = [E], {E:0}, [[-1]*6]

def step(i,s):
    j = moves[i][s]
    if j >= 0: return j
    a = states[i]
    b = list(a)
    b[s] = -a[s]
    for k,c in cols[s]: b[k] += c*a[s]
    b = tuple(b)
    j = ids.get(b)
    if j is None:
        j = len(states)
        ids[b] = j
        states.append(b)
        moves.append([-1]*6)
    moves[i][s], moves[j][s] = j,i
    return j

def val(p):
    i = 0
    for s in p: i = step(i,s)
    return i

@cache
def reduced(i):
    if not i: return ()
    s = next(s for s,a in enumerate(states[i]) if a < 0)
    return reduced(step(i,s))+(s,)

@cache
def down(i):
    if not i: return ()
    s = reduced(i)[-1]
    j = step(i,s)
    D = (j,)+tuple(step(k,s) for k in down(j))
    assert len(set(D)) == len(reduced(i))
    return D

def interval(p):
    I = {0}
    for s in p:
        I |= {step(i,s) for i in I if states[i][s] > 0}
    return I

X = val(word("bcbA"))
def inspect(p):
    I = interval(p)
    assert X in I
    d = {i:len(down(i)) for i in I}
    star = set()
    for i in I:
        D = down(i)
        for j in D: d[j] += 1
        if X in D: star.add(i)
    assert d[X] == 4+len(star) and min(d.values()) >= len(p)
    return d,star

@cache
def marked(i):
    p = reduced(i)
    if len(p) != 8: return False
    if val(s for s in p if s < 3) != val(word("bcab")): return False
    if val(s for s in p if s >= 3) != val(word("ABAB")): return False
    j = X
    for s in reversed(p):
        if states[j][s] < 0: j = step(j,s)
    return j == 0

@cache
def upper(i):
    # For any cover v, choose a right descent s of v. By lifting,
    # v=i*s, or s is a descent of i and v*s covers i*s.
    U = set()
    for s,a in enumerate(states[i]):
        assert a != 0
        j = step(i,s)
        if a > 0:
            U.add(j)
        else:
            U.update(step(k,s) for k in upper(j) if states[k][s] > 0)
    return frozenset(U)

L,R = word("bcabcab"),word("BABCBAB")
tops, weights = {},Counter()
for pos in combinations(range(14),7):
    pos = set(pos)
    l,r = iter(L),iter(R)
    p = tuple(next(l) if j in pos else next(r) for j in range(14))
    i = val(p)
    tops.setdefault(i,p)
    weights[i] += 1

seeds,parents = {},defaultdict(set)
stage,raw = Counter(),Counter()
for w,p in tops.items():
    d,star = inspect(p)
    marks = {j for j in d if marked(j)}
    best = max(d[j] for j in marks)
    stage[best] += 1
    raw[best] += weights[w]
    buffer = {j for j in marks if d[j] >= 16}
    if not buffer: continue
    seeds[w] = (d[X],{j for j in star if d[j]>14},buffer)
    for v in upper(w):
        assert len(reduced(v)) == 15 and w in down(v)
        parents[v].add(w)

print("length 14 (best marked degree : distinct tops, raw shuffles):",
      [(k,stage[k],raw[k]) for k in sorted(stage)])
print("buffered tops, cover incidences, distinct covers:",
      len(seeds),sum(map(len,parents.values())),len(parents),flush=True)

source_degrees,zero_stars,transitions = Counter(),Counter(),Counter()
old_survival = Counter()
best_example = None
witnesses = []
for v,ws in parents.items():
    assert ws == set(down(v)).intersection(seeds)
    p = reduced(v)
    d,star = inspect(p)
    pos = {j for j in star if d[j]>15}
    source_degrees[d[X]] += 1
    if d[X] == 15: zero_stars[len(pos)] += 1
    for w in ws:
        dx,old,buffer = seeds[w]
        assert dx <= d[X] and all(d[z] >= 16 for z in buffer)
        transitions[dx,d[X]] += 1
        if d[X] != 15: continue
        old_survival[len(old),len(old & pos),len(pos-old)] += 1
        z = max(buffer,key=lambda j:(d[j],text(reduced(j))))
        key = (len(pos),len(old & pos),text(tops[w]),text(p))
        if best_example is None or key < best_example[0]:
            best_example = (key, {
                "w":text(tops[w]),"v":text(p),"x":"bcbA",
                "z":text(reduced(z)),"|I_v|":len(d),
                "d_v(z)":d[z],"d_v(x)":d[X],
                "upward_star_at_x":sorted((text(reduced(j)),d[j]) for j in star),
                "old_detectors_now_zero":sorted(text(reduced(j)) for j in old-pos)})
        if not pos:
            witnesses.append((text(tops[w]),text(p),text(reduced(z))))
print("distinct covers by d_v(x):",sorted(source_degrees.items()))
print("distinct zero-source covers by number of positive upward neighbors:",
      sorted(zero_stars.items()))
print("parent-cover incidences by (old, new source degree):",
      sorted(transitions.items()))
print("zero-source incidences by (#old detectors, #surviving, #new):",
      sorted(old_survival.items()))
print("minimum-detector zero-source example:",best_example)
print("counterexamples:",witnesses)
```
