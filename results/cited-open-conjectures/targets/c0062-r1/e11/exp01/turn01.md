```python
from collections import Counter
from itertools import chain

def shapes(s):
    mu = tuple(x for x in range(2*s-1, 0, -2) for _ in range(2))
    lam = (mu[0]+1,) + mu[1:-1] + (0,)
    layers = [[((), 0)]]
    for i in range(1, len(mu)):
        b = lam[:i]
        layer = [(b, 1)]
        for j, x in enumerate(b):
            if x > (b[j+1] if j+1 < i else 0):
                layer.append((b[:j] + (x-1,) + b[j+1:], 0))
        layers.append(layer)
    layers.append([(lam, 0)])
    return lam, mu, layers

def interlaces(a, b):
    return all(b[j] >= x >= b[j+1] for j, x in enumerate(a))

def hooks(a, i, j, k):  # j is a one-based column
    arm = a[i] - j
    leg = sum(x >= j for x in a[i+1:])
    return k*arm + leg + 1, k*(arm+1) + leg

def psi(a, b, k):
    # Macdonald P branching: product of b_a(x)/b_b(x) on R minus C.
    old = a + (0,)
    cols = {j for u, v in zip(old, b) for j in range(u+1, v+1)}
    e = Counter()
    for i, u in enumerate(a):
        if b[i] == u:
            continue
        for j in range(1, u+1):
            if j not in cols:
                h, g = hooks(a, i, j, k)
                H, G = hooks(b, i, j, k)
                e[h] += 1
                e[G] += 1
                e[g] -= 1
                e[H] -= 1
    return e

def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def mul_bin(p, h):
    a = p + [0]*h
    for i, v in enumerate(p):
        a[i+h] -= v
    return a

def normalize(terms):
    # Each term represents p(t) times product_h (1-t^h)^e[h].
    keys = set(chain.from_iterable(e for e, p in terms))
    base = {h:min(e.get(h, 0) for e, p in terms) for h in keys}
    total = []
    for e, p in terms:
        for h in keys:
            for _ in range(e.get(h, 0)-base[h]):
                p = mul_bin(p, h)
        total.extend([0]*max(0, len(p)-len(total)))
        for i, v in enumerate(p):
            total[i] += v
    return Counter({h:v for h,v in base.items() if v}), trim(total)

def expand(e, p):
    p = p[:]
    if not p:
        return []
    for h, n in e.items():
        for _ in range(n):
            p = mul_bin(p, h)
    for h, n in e.items():
        for _ in range(-n):
            assert len(p) > h
            for i in range(h, len(p)):
                p[i] += p[i-h]
            assert not any(p[-h:]), ("inexact division", h)
            del p[-h:]
    return trim(p)

def integral_factor(lam, k):
    e = Counter(hooks(lam,i,j,k)[0] for i,u in enumerate(lam)
                for j in range(1,u+1))
    e[1] -= sum(lam)
    return e

def scan(s, k):
    lam, mu, layers = shapes(s)
    dp = {((), 0):(Counter(), [1])}
    for layer in layers[1:]:
        nxt = {}
        for b, pb in layer:
            terms = []
            for (a, pa), (e, p) in dp.items():
                if not interlaces(a, b):
                    continue
                f = e.copy()
                f.update(psi(a,b,k))
                if pb and not pa:
                    f[1] += 1
                    v = [-x for x in p]
                elif pb and pa:
                    v = [0]+p
                else:
                    v = p
                terms.append((f,v))
            if terms:
                f, v = normalize(terms)
                if v:
                    nxt[b,pb] = f,v
        dp = nxt
    e, p = dp.get((lam,0), (Counter(), []))
    e.update(integral_factor(lam,k))
    return expand(e,p)

def charge(word):
    w = list(word)
    total = 0
    while w:
        pos, index, chosen = -1, 0, set()
        for letter in range(1,max(w)+1):
            j = next((i for i in range(pos+1,len(w)) if w[i]==letter), None)
            if j is None:
                j = w.index(letter)
                index += 1
            total += index
            chosen.add(j)
            pos = j
        w = [v for i,v in enumerate(w) if i not in chosen]
    return total

def k1_reference(s):
    lam, mu, layers = shapes(s)
    counts = Counter()
    def visit(i, a, rows):
        if i == len(layers):
            counts[charge(chain.from_iterable(reversed(row) for row in rows))] += 1
            return
        for b, pb in layers[i]:
            if pb == 0 and interlaces(a,b):
                old = a+(0,)
                visit(i+1, b, [row+[i]*(v-u) for row,u,v in zip(rows+[[]],old,b)])
    visit(1, (), [])
    p = [counts[i] for i in range(max(counts)+1)]
    return p, expand(integral_factor(lam,1),p)

print("s k | support | low,high coefficients | interior zeros | negatives | midpoint coefficient", flush=True)
for s in (3,4,5):
    kostka, ref = k1_reference(s)
    assert scan(s,1) == ref
    print("charge check s =", s, "K coefficients from degree 0:", kostka, flush=True)
    for k in (2,5,11):
        p = scan(s,k)
        lo = next(i for i,v in enumerate(p) if v)
        hi = len(p)-1
        neg = [(i,v) for i,v in enumerate(p) if v<0]
        print(s,k,(lo,hi),(p[lo],p[hi]),p[lo:].count(0),len(neg),
              ((lo+hi)//2,p[(lo+hi)//2]),"first negative:",neg[:1],flush=True)
```
