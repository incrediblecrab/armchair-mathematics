```python
from collections import Counter
from functools import cache
from itertools import combinations

S = "abcABC"
def word(s): return tuple(S.index(c) for c in s)
def text(p): return "".join(S[i] for i in p)

# State of g: the six simple-coroot pairings of g^{-1}rho.
# rho has all pairings 1, so its stabilizer is trivial.
E = (1,) * 6
cols = (((1,1),), ((0,1),(2,2),(4,2)), ((1,1),),
        ((4,2),), ((1,2),(3,1),(5,1)), ((4,2),))

@cache
def step(v, s):
    u = list(v)
    u[s] = -v[s]
    for j,k in cols[s]:
        u[j] += k*v[s]
    return tuple(u)

@cache
def val(p):
    return step(val(p[:-1]), p[-1]) if p else E

def interval(p):
    I = {E: ()}
    for s in p:
        for v,r in list(I.items()):
            if v[s] > 0:
                u = step(v,s)
                if u not in I:
                    I[u] = r+(s,)
    return I

@cache
def down(p):
    if not p: return ()
    r,s = p[:-1],p[-1]
    assert val(r)[s] > 0
    # Delete one letter, retaining even the nonreduced deletion products.
    D = (val(r),) + tuple(step(u,s) for u in down(r))
    assert len(set(D)) == len(p)
    return D

def graph(I):
    d = {v:len(r) for v,r in I.items()}
    for r in I.values():
        for u in down(r):
            d[u] += 1
    return d

X = val(word("bcbA"))
@cache
def above_x(p):
    u = X
    for s in reversed(p):
        if u[s] < 0:
            u = step(u,s)
    return u == E

@cache
def marked(p):
    return (len(p) == 8 and
            val(tuple(s for s in p if s < 3)) == val(word("bcab")) and
            val(tuple(s for s in p if s >= 3)) == val(word("ABAB")) and
            above_x(p))

L,R = word("bcabcab"),word("BABCBAB")
for p,x,z in [(L,"bcb","bcab"),(R,"A","ABAB")]:
    I = interval(p)
    d = graph(I)
    print("factor control (top, |I|, d(source), d(mark)):",
          text(p),len(I),d[val(word(x))],d[val(word(z))])

tops = {}
multiplicity = Counter()
for positions in combinations(range(14),7):
    pos = set(positions)
    il,ir = iter(L),iter(R)
    p = tuple(next(il) if j in pos else next(ir) for j in range(14))
    v = val(p)
    tops.setdefault(v,p)
    multiplicity[v] += 1

classes,shuffles,pairs = Counter(),Counter(),Counter()
positive_above = Counter()
buffered = []
samples = {}
for v,p in tops.items():
    I = interval(p)
    assert len(I[v]) == 14 and X in I
    d = graph(I)
    assert min(d.values()) >= 14
    star = [u for u,r in I.items() if X in down(r)]
    assert len(star)+4 == d[X]
    marks = [u for u,r in I.items() if marked(r)]
    for u in marks:
        pairs[d[u]] += 1
    best = max((d[u] for u in marks),default=None)
    pos = sum(d[u]>14 for u in star)
    key = (best,d[X],pos)
    classes[key] += 1
    shuffles[key] += multiplicity[v]
    anypos = any(d[u]>14 and above_x(r) for u,r in I.items())
    positive_above[d[X],pos,anypos] += 1
    if best is not None and best >= 16:
        buffered.append(text(p))
    if best not in samples or (d[X],pos) < samples[best][0]:
        samples[best] = ((d[X],pos),text(p),len(I),
                         sorted((text(I[u]),d[u]) for u in marks),
                         sorted((text(I[u]),d[u]) for u in star))

print("shuffles, distinct tops:",sum(multiplicity.values()),len(tops))
print("(max marked degree or None, source degree, #positive upward neighbors)"
      " : distinct tops, raw shuffles")
for k in sorted(classes,key=repr):
    print(k,classes[k],shuffles[k])
print("marked (distinct top, vertex) pairs by degree:",sorted(pairs.items()))
print("(source degree, #positive upward neighbors, positive anywhere above source)"
      " : distinct tops",sorted(positive_above.items()))
print("representatives requiring all length-15 covers:",buffered)
for k in sorted(samples,key=repr):
    print("example for max marked degree",k,
          "(source degree and detector count; top; |I|; marks; complete upward star):",
          samples[k])
```
