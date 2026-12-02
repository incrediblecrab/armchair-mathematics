```python
from collections import Counter
from functools import cache
from time import monotonic

# Remove the block-count cutoff, while keeping exactly the same symmetry and J.
# Every fixed nonidentity element has a right descent. If neither a nor b is
# a descent, both c and d are descents and stripping cd lowers length by two.
# Thus ascent-only enumeration in a,b,h exhausts all fixed elements by length.
BOUND = 22
start = monotonic()
P = [(1, 1, 1, 1)]
ids = {P[0]: 0}
ell = [0]
right = [[-1]*4]

def step(p, s):
    a,b,c,d = p
    if s == 0: return -a,b+a,c+a,d+a
    if s == 1: return a+b,-b,c+b,d+b
    if s == 2: return a+c,b+c,-c,d
    return a+d,b+d,c,-d

def mul(u,s):
    v = right[u][s]
    if v < 0:
        q = step(P[u],s)
        v = ids.get(q)
        n = ell[u] + (1 if P[u][s] > 0 else -1)
        if v is None:
            v = ids[q] = len(P)
            P.append(q)
            ell.append(n)
            right.append([-1]*4)
        assert ell[v] == n
        right[u][s], right[v][s] = v,u
    return v

def desc(u):
    return next(i for i,k in enumerate(P[u]) if k < 0)

def mask(u):
    p = P[u]
    return (p[2] < 0) + 2*(p[3] < 0)

def source(u):
    return P[u][2] == P[u][3] < 0

@cache
def word(u):
    if not u: return ()
    s = desc(u)
    return word(mul(u,s))+(s,)

@cache
def down(u):
    if not u: return ()
    s = desc(u)
    p = mul(u,s)
    D = (p,) + tuple(mul(v,s) for v in down(p))
    assert len(set(D)) == ell[u] and all(ell[v] < ell[u] for v in D)
    return D

@cache
def fixed_down(u):
    return tuple(v for v in down(u) if source(v))

def name(u):
    return ''.join('abcd'[s] for s in word(u)) or 'e'

def embedding(x,v):
    ans = []
    for i,s in reversed(list(enumerate(word(v),1))):
        if P[x][s] < 0:
            x = mul(x,s)
            ans.append(i)
    return None if x else ans[::-1]

def walk(p,letters):
    for s in letters: p = step(p,s)
    return p

def show(tag,w,x,I,deg):
    # Independently multiply by every reflection label occurring in the ideal.
    # Each is the final-letter conjugate of some canonical-word prefix in I.
    labels = {walk(P[v], reversed(word(mul(v,desc(v))))) for v in I if v}
    def direct(v):
        return {k for t in labels if (k := ids.get(walk(t,word(v)))) in I}
    L = ell[w]
    N = direct(x)
    assert len(N) == deg[x]
    key = lambda v: (ell[v],name(v))
    up = sorted((v for v in N if ell[v] > ell[x]),key=key)
    assert set(up) == {v for v in I if x in fixed_down(v)}
    elig = [v for v in up if mask(v) == 3]
    rejected = [v for v in up if mask(v) != 3 and deg[v] > L]
    z = next(iter(rejected),None)
    if z is None:
        z = min((v for v in I if deg[v] > L and embedding(x,v) is not None),key=key)
    for v in set(elig+rejected+[z]):
        assert len(direct(v)) == deg[v]
    def deleted(v):
        return next(i+1 for i in range(len(word(v)))
                    if walk(P[0],word(v)[:i]+word(v)[i+1:]) == P[x])
    print(tag, 'w,length,|I|,labels=', (name(w),L,len(I),len(labels)),
          'x,length,degree=', (name(x),ell[x],deg[x]), flush=True)
    print('positive z,degree,x positions in z,z positions in w:',
          (name(z),deg[z],embedding(x,z),embedding(z,w)))
    print('eligible upward (word,degree,deletion position giving x):',
          [(name(v),deg[v],deleted(v)) for v in elig])
    print('positive ineligible (word,degree,retained J descents):',
          [(name(v),deg[v],('none','c','d','cd')[mask(v)]) for v in rejected],flush=True)

layers = [set() for _ in range(BOUND+1)]
layers[0].add(0)
for L,layer in enumerate(layers):
    for w in layer:
        p = P[w]
        assert p[2] == p[3] and ell[w] == L
        if L < BOUND:
            for s in (0,1):
                if p[s] > 0: layers[L+1].add(mul(w,s))
        if L+2 <= BOUND and p[2] > 0:
            layers[L+2].add(mul(mul(w,2),3))

total = Counter()
shown = set()
for L,layer in enumerate(layers):
    tops = [w for w in layer if source(w)]
    batch = Counter()
    for w in sorted(tops,key=name):
        a,b,_,_ = P[w]
        if a > b: continue
        mult = 1 if a == b else 2  # the additional a<->b diagram symmetry
        if monotonic()-start > 235:
            print('Time guard; exhaustive through ambient length',L-1,dict(total),flush=True)
            raise SystemExit
        I = {0}
        for s in word(w):
            I |= {mul(u,s) for u in I}
        degree = {u:ell[u] for u in I}
        for v in I:
            for u in down(v): degree[u] += 1
        assert min(degree.values()) == degree[w] == L

        above = {v for v in I if degree[v] > L}
        flags = {}
        for v in above:
            flag = 1 << mask(v)
            for x in fixed_down(v):
                flags[x] = flags.get(x,0) | flag
        for v in sorted(I,key=ell.__getitem__,reverse=True):
            if v in above: above.update(down(v))

        batch['tops'] += mult
        for x in I:
            if not source(x): continue
            batch['pairs'] += mult
            bits = flags.get(x,0)
            paired = bool(bits & 2)
            assert paired == bool(bits & 4)
            zero = degree[x] == L
            if zero: batch['zero'] += mult
            if paired: batch['paired losses'] += mult
            if paired and not bits & 8: batch['paired losses and no eligible positive'] += mult
            if zero and x in above:
                batch['zero with positivity above'] += mult
                if paired: batch['zero with paired losses'] += mult
                if not bits & 8:
                    show('COUNTEREXAMPLE',w,x,I,degree)
                    raise SystemExit
            tag = ('paired losses, no eligible positive' if paired and not bits & 8
                   else 'paired losses' if paired
                   else 'zero with positivity above' if zero and x in above else None)
            if tag and tag not in shown:
                shown.add(tag)
                show(tag,w,x,I,degree)
    assert batch['tops'] == len(tops)
    total.update(batch)
    if tops: print('Completed ambient length',L,'cumulative',dict(total),flush=True)
print('NO COUNTEREXAMPLE through ambient length',BOUND,'without a block-count cap.',flush=True)
```
