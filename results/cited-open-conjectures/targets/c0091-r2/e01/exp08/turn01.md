```python
from itertools import product, combinations
from math import gcd, isqrt

def canonical(s):
    labels = {}
    return tuple(labels.setdefault(x, len(labels)) for x in s)

C = range(4)
states = [(a,b,r,s,t,w) for a,b,r,s,t,w in product(C, repeat=6)
          if a != b and r != t and s != w and a != t and b != w]
index = {s:i for i,s in enumerate(states)}
pred = [[] for _ in states]
for i,(a,b,r,s,t,w) in enumerate(states):
    for x,y in product(C, repeat=2):
        if (x != b and y != t and x != y and
            len({a,x,w}) == 2 and len({r,y,a}) == 2):
            pred[index[b,x,s,t,w,y]].append(i)

# Keep the initial labels fixed: a bit means reachability from one
# specific labelled representative, not from its whole colour orbit.
reps = sorted({canonical(s) for s in states})
roots = [index[s] for s in reps]
weights = [sum(canonical(q) == s for q in states) for s in reps]
initial = [0]*len(states)
for j,i in enumerate(roots):
    initial[i] = 1 << j

hist = [tuple(initial)]
seen = {hist[0]: 0}
for n in range(1, 401):
    old = hist[-1]
    new = []
    for ps in pred:
        bits = 0
        for i in ps:
            bits |= old[i]
        new.append(bits)
    new = tuple(new)
    if new in seen:
        start, period = seen[new], n-seen[new]
        break
    hist.append(new)
    seen[new] = n
else:
    raise RuntimeError("No complete frontier repetition through length 400")

def at(n):
    return hist[n if n < len(hist) else start+(n-start)%period]

def closes(n,j):
    return bool(at(n)[roots[j]] & (1 << j))

def diag(n):
    return sum(w for j,w in enumerate(weights) if closes(n,j))

def witness(n,j):
    cur = roots[j]
    path = [cur]
    for k in range(n,0,-1):
        cur = next(i for i in pred[cur] if at(k-1)[i] & (1 << j))
        path.append(cur)
    path.reverse()
    assert path[0] == path[-1] == roots[j]
    u = [states[i][1] for i in path[:-1]]
    v = [states[i][5] for i in path[:-1]]
    for i in range(n):
        U = {u[i-1], u[(i+1)%n], v[i]}
        V = {v[(i-2)%n], v[(i+2)%n], u[i]}
        assert len(U) == len(V) == 2 and u[i] not in U and v[i] not in V
    return ''.join(map(str,u)), ''.join(map(str,v))

print("states, transitions, anchored representatives:", len(states),
      sum(map(len,pred)), len(reps))
print("first repeated frontier: F[%d] = F[%d]" % (start+period,start))
print("positive labelled diagonal entries (length, count) through one period:",
      [(n,diag(n)) for n in range(1,start+period+1)])
print("eventual rejected residues modulo", period, ":",
      sorted(n%period for n in range(start,start+period) if diag(n)==0))
primes = [n for n in range(7,10001) if all(n%d for d in range(2,isqrt(n)+1))]
bad = [p for p in primes if not diag(p)]
print("primes through 10000: screened, rejected, first rejections:",
      len(primes),len(bad),bad[:40])
for p in primes[:4]:
    if diag(p):
        j = next(j for j in range(len(reps)) if closes(p,j))
        print("prime witness (p, u, v):", p, *witness(p,j))

# Two closed walks at the identical labelled state may be concatenated.
pairs = [( (a-1)*(b-1), a,b,j) for j in range(len(reps))
         for a,b in combinations([n for n in range(3,31) if closes(n,j)],2)
         if gcd(a,b)==1]
if pairs:
    conductor,a,b,j = min(pairs)
    print("common root:", reps[j], "all lengths >=", conductor)
    for n in (a,b):
        print("return block (length, u, v):", n, *witness(n,j))
```
