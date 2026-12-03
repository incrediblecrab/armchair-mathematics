```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from math import gcd

# Finish the 34 six-point pair-sum types that survived turn 6.
# Rank five forces normalized order <=32. For each of the seven
# rank-four types, parametrize ALL realizations, including torsion.
seeds = [
    (514,(0,257,288,226,483,31)),
    (1028,(0,514,771,257,352,866)),
    (1028,(0,514,771,257,828,57)),
    (514,(0,257,40,474,217,434)),
    (257,(0,205,52,153,104,101)),
    (257,(0,113,144,226,31,195)),
    (771,(0,514,257,507,764,250)),
]
pairs = list(combinations_with_replacement(range(6),2))
triples = list(combinations_with_replacement(range(6),3))
rows = [(*p,*q) for p,q in combinations(pairs,2) if set(p).isdisjoint(q)]
ri = {r:i for i,r in enumerate(rows)}
ti = {t:i for i,t in enumerate(triples)}
P2, P3 = [], []
for p in permutations(range(6)):
    def image(r):
        i,j,k,l = map(p.__getitem__,r)
        a,b = sorted((tuple(sorted((i,j))),tuple(sorted((k,l)))))
        return 1 << ri[(*a,*b)]
    P2.append([image(r) for r in rows])
    P3.append([ti[tuple(sorted(p[i] for i in t))] for t in triples])

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def subs(m):
    u = m
    while True:
        yield u
        if not u:
            break
        u = (u-1) & m

def key2(n,C):
    return sum(1<<i for i,(a,b,c,d) in enumerate(rows)
               if (C[a]+C[b]-C[c]-C[d]) % n == 0)

def shape(v):
    lab = {}
    return bytes(lab.setdefault(x,len(lab)) for x in v)

def data(n,C):
    @lru_cache(None)
    def window(t):
        return sum(1 << ((i+t)%n) for i in C)
    @lru_cache(None)
    def witness(h):
        if not h:
            return (1<<n)-1
        i = (h & -h).bit_length()-1
        return sum(1<<t for c in C if not h & ~window(t := (i-c)%n))
    @lru_cache(None)
    def candidates(t,k):
        return {y for y in subs(window(t))
                if y.bit_count() <= k and witness(y).bit_count() >= 2}
    roots = []
    for h in subs(window(0)):
        if h and (m := witness(h)).bit_count() >= 2:
            A = set.union(*(candidates(t,h.bit_count()) for t in bits(m)))
            roots.append(Counter(witness(y) for y in A))
    return roots

def exact(roots):
    best, choice = 1, None
    for wt in sorted(roots,key=lambda w:-sum(w.values())):
        if sum(wt.values()) <= best:
            continue
        M = sorted(wt,key=lambda x:(-wt[x],x.bit_count(),x))
        adj = [sum(1<<j for j,y in enumerate(M) if i!=j and x&y)
               for i,x in enumerate(M)]
        w = [wt[x] for x in M]
        def branch(p,score,sel):
            nonlocal best,choice
            if score > best:
                best,choice = score,[M[i] for i in sel]
            order,ub = [],[]
            rem,cost = p,0
            while rem:
                avail,price = rem,0
                while avail:
                    u = avail & -avail
                    i = u.bit_length()-1
                    rem ^= u
                    avail &= ~u & ~adj[i]
                    price = max(price,w[i])
                    order.append(i)
                    ub.append(cost+price)
                cost += price
            for i,z in zip(reversed(order),reversed(ub)):
                if score+z <= best:
                    return
                branch(p & adj[i],score+w[i],sel+[i])
                p ^= 1<<i
        branch((1<<len(M))-1,0,[])
    return best,choice

def verify_win(n,C,selected):
    full = (1<<n)-1
    B = full ^ sum(1<<c for c in C)
    shifts = [((B<<t)&full) | (B>>(n-t)) for t in range(n)]
    # Enumerate every base subset with a nonempty mask exactly once.
    # All omitted subsets have empty mask and are charged to N.
    possible = {full ^ h for W in shifts for h in subs(full ^ W)}
    ww = Counter()
    for S in possible:
        ww[sum(1<<t for t,W in enumerate(shifts) if S&W == W)] += 1
    assert 0 not in ww
    ww[0] = (1<<n)-len(possible)
    if n <= 22:
        assert ww == Counter(sum(1<<t for t,W in enumerate(shifts) if S&W == W)
                             for S in range(1<<n))
    assert all(x&y for x in selected for y in selected)
    I = sum(ww[x] for x in selected)
    N = sum(k for x,k in ww.items() if any(not x&y for y in selected))
    surplus = ((1<<(n-6))-1)*I-N
    assert surplus > 0
    print("WIN n C selected_masks I N surplus",n,C,selected,I,N,surplus,flush=True)
    raise SystemExit

status,seen3 = {},set()
scores,ties,counts = Counter(),[],Counter()
passing = 0
def inspect(n,C,source):
    global passing
    counts[source] += 1
    key = key2(n,C)
    roots = None
    if key not in status:
        roots = data(n,C)
        good = any(sum(w.values()) > 64 for w in roots)
        passing += int(good)
        ix = list(bits(key))
        for p in P2:
            status[sum(p[i] for i in ix)] = good
    if not status[key]:
        return
    v = [(C[i]+C[j]+C[k])%n for i,j,k in triples]
    if shape(v) in seen3:
        return
    seen3.update(shape(v[i] for i in p) for p in P3)
    best,chosen = exact(roots if roots is not None else data(n,C))
    if best > 64:
        verify_win(n,C,chosen)
    scores[best] += 1
    if best == 64:
        stabilizer = sum({(x+t)%n for x in C} == set(C) for t in C)
        ties.append((n,C,stabilizer))

for n in range(6,33):
    seen = set()
    units = [a for a in range(1,n) if gcd(n,a)==1]
    for x in combinations(range(1,n),5):
        C = (0,)+x
        if C in seen or gcd(n,*x)!=1:
            continue
        seen.update(tuple(sorted(a*(j-i)%n for j in C)) for i in C for a in units)
        inspect(n,C,"finite")
print("orders_through_32",dict(counts),"passing_pair_types",passing,
      "ternary_refinements",sum(scores.values()),flush=True)

def bez(a,b):
    if not b:
        return abs(a), (1 if a>=0 else -1), 0
    g,x,y = bez(b,a%b)
    return g,y,x-(a//b)*y

def components(key):
    # All points c_i in Q/Z are F_i/D + sum(A[j][i]*y_j).
    A = [tuple(int(i==j) for i in range(6)) for j in range(1,6)]
    D,Fs = 1,[(0,)*6]
    for i in bits(key):
        a,b,c,d = rows[i]
        def ev(X):
            return X[a]+X[b]-X[c]-X[d]
        if not any(map(ev,A)):
            continue
        for j in range(1,len(A)):
            u,v = ev(A[0]),ev(A[j])
            if not v:
                continue
            g,h,k = bez(u,v)
            X,Y = A[0],A[j]
            A[0] = tuple(h*x+k*y for x,y in zip(X,Y))
            A[j] = tuple((-v//g)*x+(u//g)*y for x,y in zip(X,Y))
        X = A.pop(0)
        if ev(X) < 0:
            X = tuple(-x for x in X)
        g = ev(X)
        Fs = {tuple((g*f+(j*D-ev(F))*x)%(g*D) for f,x in zip(F,X))
              for F in Fs for j in range(g)}
        D *= g
    assert len(A)==1
    return A[0],D,Fs

for n,C in seeds:
    key = key2(n,C)
    X,D,Fs = components(key)
    vals = [X[i]+X[j]+X[k] for i,j,k in triples]
    ks = {abs(a-b) for a,b in combinations(vals,2) if a!=b}
    assert ks and D*max(ks)<=48
    # A nonconstant ternary equality at parameter y forces k*D*y=0
    # in Q/Z for one of these k. Otherwise y=1/53 realizes exactly
    # the generic ternary pattern. Check the original pair type since
    # imposing an independent row basis alone need not impose all rows.
    for F in Fs:
        params = {(0,1),(1,53)}
        for k in ks:
            q = D*k
            params.update((j//gcd(j,q),q//gcd(j,q)) for j in range(q))
        for j,q in sorted(params):
            N = D*q
            Y = tuple((q*f+D*j*x)%N for f,x in zip(F,X))
            g = gcd(N,*Y)
            N,Y = N//g,tuple(t//g for t in Y)
            if len(set(Y))==6 and key2(N,Y)==key:
                inspect(N,Y,"rank4_parameter")

assert passing == 34
print("c=6 all cyclic orders; realizations",dict(counts),"passing_pair_types",passing,
      "unlabeled_ternary_refinements",sum(scores.values()),
      "exact_singleton_free_maxima",sorted(scores.items()),
      "ties_(n,C,stabilizer_order)",ties,
      "unrestricted_alpha=64; exact_optimum_surplus=0",flush=True)
```
