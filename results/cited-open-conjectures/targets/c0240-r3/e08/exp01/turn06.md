```python
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_
from collections import Counter
from pysat.solvers import Solver

n = 31
U = (1 << n) - 1

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rot(x, t):
    t %= n
    return ((x << t) & U) | (x >> (n-t))

def mul(x, a):
    return sum(1 << ((j*a) % n) for j in bits(x))

def canonD(D):
    d = D.bit_count()
    centered = rot(D, -sum(bits(D))*pow(d, -1, n))
    return min(mul(centered, a) for a in range(1, n))

triples = []
for a,b in combinations(range(1,n), 2):
    T = 1 | (1 << a) | (1 << b)
    if T == min(T, rot(T,-a), rot(T,-b)):
        triples.append((a,b,T))
assert len(triples) == 145

def avoid(X, edges):
    # Count assignments on X that contain none of edges.
    es = []
    for e in sorted(set(edges), key=lambda x:(x.bit_count(),x)):
        assert not e & ~X
        if not e:
            return 0
        if all(q & e != q for q in es):
            es.append(e)
    support = reduce(or_, es, 0)
    return (1 << (X ^ support).bit_count()) * active(tuple(es))

@lru_cache(None)
def active(es):
    if not es:
        return 1
    V = reduce(or_, es)
    unit = reduce(or_, (e for e in es if e.bit_count()==1), 0)
    if unit:
        return avoid(V ^ unit, [e for e in es if not e & unit])
    freq = Counter(i for e in es for i in bits(e))
    v = 1 << max(freq, key=freq.get)
    return (avoid(V ^ v, [e for e in es if not e & v]) +
            avoid(V ^ v, [e & ~v for e in es]))

def small_weight(R, K):
    # Count S with exactly these witnesses, by forcing their B-translates
    # present and forbidding the residual edge of every other translate.
    forced = reduce(or_, (R[i] for i in bits(K)), 0)
    return avoid(U ^ forced, [r & ~forced for i,r in enumerate(R)
                              if not K & (1 << i)])

def omission_certificate(R):
    # Exact pruning certificate for the dense cases: every two different
    # sets in one XOR coset differ on every B-translate. Hence even before
    # imposing any singleton-trace conflicts there is at most one per coset.
    k = R[0].bit_count()
    q = (1 << k)-1
    def var(i, x):
        return 1+i*q+x-1
    with Solver(name='g3') as sol:
        for i in range(n):
            sol.add_clause([var(i,x) for x in range(1,q+1)])
            for x,y in combinations(range(1,q+1),2):
                sol.add_clause([-var(i,x),-var(i,y)])
        for r in R:
            pts = list(bits(r))
            for i,j in combinations(pts,2):
                for x in range(1,q+1):
                    sol.add_clause([-var(i,x),-var(j,x)])
            if k == 3:
                i,j,h = pts
                for x in range(1,q+1):
                    for y in range(1,q+1):
                        if x != y:
                            sol.add_clause([-var(i,x),-var(j,y),-var(h,x^y)])
        for j,i in enumerate(bits(R[0])):
            sol.add_clause([var(i,1<<j)])
        assert sol.solve(), ("no column certificate", R[0])
        model = set(sol.get_model())
        cols = [next(x for x in range(1,q+1) if var(i,x) in model)
                for i in range(n)]
    rows = [sum(1<<i for i,x in enumerate(cols) if x & (1<<j))
            for j in range(k)]
    words = [0]
    for r in rows:
        words += [x^r for x in words]
    assert len(set(words)) == 1<<k
    assert all(len({x&r for x in words}) == 1<<k for r in R)
    assert all(x&r for x in words[1:] for r in R)
    return rows, (1<<n)//len(words)

previous_D = [1,1,6,38,187,811,2846,8528,21731,47801,91148,151924,221959,
              285357,323396,323396,285357,221959,151924,91148,47801,21731,8528,
              2846,811,187,38]
previous_closed = [0,0,6,1,26,467,4379,25778,103894,326370,904495,2289433,
                   5000497,9112889,13977669,18229626,20179178,18935491,15043636,
                   10098794,5737161,2754006,1118126,381052,109457,25301,4949]
previous_over = [0]*16 + [1,3,5,7,10,17,30,84,1508,25296,4949]
tot = [sum(previous_D), sum(previous_closed), sum(previous_over)]

for d in (28,29,30):
    k = n-d
    ds = sorted({canonD(U ^ sum(1<<p for p in ps))
                 for ps in combinations(range(n),k)})
    closed = over = 0
    peak = (0,0,0)
    for D in ds:
        R = [rot(U^D,t) for t in range(n)]
        rows,cap = omission_certificate(R)
        assert cap == 1<<d
        w1 = small_weight(R,1)
        w2 = [0] + [small_weight(R,1|(1<<i)) for i in range(1,16)]
        f = lambda i: min(i,n-i)
        A = cap - w1 - 2*sum(w2)
        P = [0] + [(1 << (n-(R[0]|R[i]).bit_count()))-w2[i] for i in range(1,16)]
        assert all(0<=p<=A<=cap for p in P)
        c = surv = 0
        for a,b,T in triples:
            forced = R[0]|R[a]|R[b]
            mask = sum(1<<i for i,r in enumerate(R) if not r & ~forced)
            if mask!=T:
                continue
            c += 1
            triple = 1 << (n-forced.bit_count())
            pair = P[f(a)]+P[f(b)]+P[f(b-a)]
            raw = 3*A-pair+triple
            doubles = pair-2*triple
            assert 0<max(doubles,A)<=min(raw,cap)
            peak = max(peak,(raw,D,T))
            surv += raw>cap
        print("D",D,"B",U^D,"certificate rows",rows,
              "singleton weight",w1,"pair weights by distance",w2[1:],
              "star",A,"closed",c,"raw_over",surv,flush=True)
        if k==1:
            # With B={b}, S is the witness mask after a fixed translation.
            # Majority on T takes half of all masks. Remove its three
            # two-element masks and add their complements (each meets every
            # mask of size >=3). The optimum is thus cap for every such T.
            for a,b,T in triples:
                pairs = [T^(1<<t) for t in bits(T)]
                added = [U^p for p in pairs]
                assert all(x.bit_count()>=3 and (x&T).bit_count()==1 for x in added)
                assert all((U^x).bit_count()<3 for x in added)
            print("d=30 exact attained anchored optimum for all triples:",cap)
        closed += c
        over += surv
        active.cache_clear()
    print("COMPLETE d",d,"reps",len(ds),"closed",closed,"raw_over",over,
          "peak_raw,D,T",peak,"certified_cap",1<<d,flush=True)
    for i,x in enumerate((len(ds),closed,over)):
        tot[i] += x

print("TOTAL d=1..30: affine D, closed translation representatives, raw_over =",tot)
print("RAW SURVIVORS d<=23 solved =",sum(previous_over[:23]),
      "d=24..27 orbit-certified =",sum(previous_over[23:]))
```
