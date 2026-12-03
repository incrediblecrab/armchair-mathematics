```python
from collections import Counter, defaultdict, deque

O = (0, 0, 0)
N = 32

# Walls of the fundamental alcove: a-c=1, a=b, b=0.
# The last two generators constitute J; the coset of g is indexed by g(O).
def s(i, p):
    a, b, c = p
    if i == 0:
        return (c + 1, b, a - 1)
    if i == 1:
        return (b, a, c)
    return (-c, -b, -a)

# Shortest words on the coset graph give minimal-representative lengths,
# independently of the proposed six-form length formula.
length = {O: 0}
todo = deque([O])
while todo:
    p = todo.popleft()
    if length[p] < 10*N:
        for i in range(3):
            r = s(i, p)
            if r not in length:
                length[r] = length[p] + 1
                todo.append(r)

def ideal(top):
    word = []
    p = top
    while p != O:
        i = next(i for i in range(3) if length.get(s(i, p)) == length[p] - 1)
        word.append(i)
        p = s(i, p)
    pts = {O}
    for i in reversed(word):
        pts |= {s(i, r) for r in pts}
    return pts, ''.join(map(str, word))

def keys(p):
    a, b, c = p
    return (a, b, c, b-c, c-a, a-b)

def lines(pts):
    buckets = [defaultdict(list) for _ in range(6)]
    for p in pts:
        for bucket, key in zip(buckets, keys(p)):
            bucket[key].append(p)
    return buckets

def counts(p, buckets):
    return tuple(len(bucket[key])-1 for bucket, key in zip(buckets, keys(p)))

def upward(p, buckets):
    return {r for bucket, key in zip(buckets, keys(p))
            for r in bucket[key] if length[r] > length[p]}

def dominant(p):
    v = sorted(p, reverse=True)
    return tuple(v if v[1] >= 0 else [-v[2], -v[1], -v[0]])

profiles = Counter()
for n in range(4, N+1):
    w = (-2*n, n, n)
    o = (-n, -n, 2*n)
    x = (-n, 2*n-1, 1-n)
    z = (1-2*n, n-1, n)
    I, word = ideal(w)
    sphere, _ = ideal(o)
    hexagon = {(a, b, -a-b) for a in range(-2*n, 2*n+1)
               for b in range(-2*n, 2*n+1)
               if max(a,b,-a-b)-min(a,b,-a-b) <= 3*n}
    assert sphere == hexagon and I == sphere-{o}, ("ideal", n)
    assert (length[o], length[w], length[x]) == (10*n, 10*n-1, 10*n-7)

    B, C = lines(sphere), lines(I)
    for p in sphere:
        a, b, c = p
        assert length[p] == sum(abs(v)-(v>0) for v in (a-b,a-c,b-c,a,b,-c))
        bounds = [min(3*n, 6*n-3*abs(v)) for v in p]
        bounds += [(6*n-abs(v))//3 for v in keys(p)[3:]]
        predicted = tuple(h-(h-p[i%3])%2 for i,h in enumerate(bounds))
        assert predicted == counts(p, B), ("line count", n, p)

    # Reachability uses all upward reflection-coset edges, not just simple steps.
    seen, todo = {x}, [x]
    while todo:
        fresh = upward(todo.pop(), C) - seen
        seen.update(fresh)
        todo.extend(fresh)
    star = upward(x, C)
    q = {p: sum(counts(p, C))-length[w] for p in seen}
    profile = (q[x], len(star), sum(q[p]>0 for p in star),
               max(q[p] for p in star), max(q.values()), len(seen))
    profiles[profile] += 1

    zero = {(-n,1-n,2*n-1), (-n,2*n,-n)}
    pos = {(n-1,1-2*n,n), (1-2*n,n,n-1),
           (-n-1,2*n-1,2-n), (2-n,2*n-1,-n-1)}
    assert star == zero | pos and all(q[p]==0 for p in zero) and all(q[p]==1 for p in pos), (n, star, q)
    assert z in seen-star-{x} and q[z]==1 and z in upward((n-1,1-2*n,n), C)
    orbit_totals = {(dominant(p), sum(counts(p,B)[:3]), sum(counts(p,B)[3:]))
                    for p in seen}
    assert orbit_totals == {((n,n,-2*n),6*n,4*n),
                            ((n+1,n-2,1-2*n),6*n,4*n),
                            ((n,n-1,1-2*n),6*n+2,4*n-2)}, (n, orbit_totals)

    if n == 4:
        print("n=4 minimal top word (0,1,2 as defined):", word)
        print("Lower quotient ideal size:", len(I), "maximal-lift top length:", length[w]+6)
        for p in [x, *sorted(star, key=lambda p:(length[p],p)), z]:
            print("point, quotient length, six line counts, full degree, defect:",
                  p, length[p], counts(p,C), sum(counts(p,C))+6, q[p])
        print("Upper interval histogram (rank above x, defect):",
              sorted(Counter((length[p]-length[x],q[p]) for p in seen).items()))
print("n=4..32 profiles (start q, upward count, positive upward count, star max q, interval max q, upper quotient size):",
      sorted(profiles.items()))
```
