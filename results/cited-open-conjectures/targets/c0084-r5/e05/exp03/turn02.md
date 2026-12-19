```python
from collections import Counter, deque
from functools import lru_cache

# For the double-rejection templates from turn 1, decide whether ANY
# J-maximal top can realize the slice, without a top-length cutoff.
E = (1, 1, 1, 1)

def step(v, i):
    a,b,c,d = v
    if i == 0: return (-a, b+a, c, d)
    if i == 1: return (a+b, -b, c+b, d)
    if i == 2: return (a, b+3*c, -c, d+c)
    return (a, b, c+d, -d)

def apply(v, word):
    for i in word:
        v = step(v,i)
    return v

def fmt(word):
    return ''.join('abcd'[i] for i in word) or 'e'

@lru_cache(None)
def red(v):
    if v == E: return ()
    i = next(i for i in range(4) if v[i] < 0)
    return red(step(v,i)) + (i,)

def eligible(v):
    return v[0] < 0 and v[3] < 0

def jmax(v):
    for i in (0,3):
        if v[i] > 0: v = step(v,i)
    return v

def lower(v,i):
    return step(v,i) if v[i] < 0 else v

def le(u,v):
    for i in reversed(red(v)):
        u = lower(u,i)
    return u == E

small = {E: ()}
layer = [E]
for n in range(1,6):
    nxt = []
    for v in layer:
        for i in range(4):
            z = step(v,i)
            if v[i] > 0 and z not in small:
                small[z] = small[v] + (i,)
                nxt.append(z)
    layer = nxt

P = [()]
for n in range(1,7):
    for i in ((1,2) if n < 6 else (1,)):
        P.append(tuple(i if j%2 == 0 else 3-i for j in range(n)))
groups = {}
for g in small.values():
    if len(g) <= 3:
        H = frozenset(apply(E,g+p+g[::-1]) for p in P)
        assert len(H) == 12
        groups.setdefault(H,g)

# Reading an expression for a top from right to left, strip i from
# each target precisely if i is its current right descent. A target
# is <= the Demazure product of the expression iff it finishes at E
# (subword/lifting property). The tail ad imposes both right descents.
# All effective transitions strictly lower the total residual length.
@lru_cache(None)
def decide(required, forbidden, tail):
    start = required + forbidden
    for i in reversed(tail):
        start = tuple(lower(v,i) for v in start)
    n = len(required)
    seen = {start}
    queue = deque([(start,())])
    while queue:
        state,scan = queue.popleft()
        if E in state[n:]:
            continue
        if all(v == E for v in state[:n]):
            expr = scan[::-1] + tail
            w = E
            for i in expr:
                if w[i] > 0: w = step(w,i)
            assert all(le(v,w) for v in required)
            assert not any(le(v,w) for v in forbidden)
            assert not tail or eligible(w)
            assert len(red(w)) == len(expr)
            return w, len(seen)
        for i in range(4):
            nxt = tuple(lower(v,i) for v in state)
            if nxt not in seen:
                seen.add(nxt)
                queue.append((nxt,scan+(i,)))
    return None, len(seen)

count = Counter()
direct = Counter()
hist = Counter()
joint = Counter()
sizes = Counter()
records = []
for H,g in groups.items():
    for m in small.values():
        C = {apply(h,m) for h in H}
        ls = {v:len(red(v)) for v in C}
        if min(ls.values()) != len(m): continue
        ranks = [[] for _ in range(7)]
        for v,n in ls.items():
            r = sum(t < n and (n-t)%2 for t in ls.values())
            ranks[r].append(v)
        assert list(map(len,ranks)) == [1,2,2,2,2,2,1]
        for k in range(2,6):
            if any(eligible(v) for v in ranks[k-1]): continue
            req = tuple(sorted(ranks[k]))
            exc = tuple(sorted(ranks[k+1]))
            for x in ranks[k-2]:
                if not eligible(x): continue
                count[k] += 1
                forced = [(p,f) for p in req for f in exc if le(f,jmax(p))]
                direct[k,bool(forced)] += 1
                answers = []
                for name,tail in [('all',()), ('J',(0,3))]:
                    w,sz = decide(req,exc,tail)
                    h = -1 if w is None else len(red(w))
                    answers.append((h,w))
                    hist[k,name,h] += 1
                    sizes[name] = max(sizes[name],sz)
                joint[k,answers[0][0],answers[1][0]] += 1
                assert not forced or answers[1][1] is None
                records.append((k,g,m,x,req,exc,forced,answers))
assert [count[k] for k in range(2,6)] == [1,16,16,0]
print('k : templates; ruled out by a single J-saturated required vertex; shortest top length histograms (-1=impossible at every length)')
for k in range(2,6):
    print(k, count[k], direct[k,True],
          {name:sorted((h,n) for (a,b,h),n in hist.items() if (a,b)==(k,name))
           for name in ('all','J')})
print('joint (k, shortest unrestricted length, shortest J length):',sorted(joint.items()))
print('max visited residual states:',dict(sizes))
for k,g,m,x,req,exc,forced,answers in records:
    if k != 2 and answers[1][1] is None: continue
    print('g, minimum, k, base:',fmt(g),fmt(m),k,fmt(red(x)))
    print('required:',[fmt(red(v)) for v in req], 'forbidden:',[fmt(red(v)) for v in exc])
    print('direct implications (required, J-maximum, forbidden <= J-maximum):',
          [(fmt(red(p)),fmt(red(jmax(p))),fmt(red(f))) for p,f in forced])
    print('shortest actual tops [unrestricted, J]:',
          [None if w is None else fmt(red(w)) for h,w in answers])
```
