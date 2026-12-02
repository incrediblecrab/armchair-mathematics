```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product

# Coordinates in (alpha_1^vee, alpha_2^vee), alpha_1 short.
O = (0, 0)
I = (1, 0, 0, 1)
E = (O, I)

def mv(M, p):
    a, b, c, d = M
    x, y = p
    return (a*x + b*y, c*x + d*y)

def mm(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

def act(h, p):
    (a, b), M = h
    x, y = mv(M, p)
    return (a+x, b+y)

def mul(h, j):
    return (act(h, j[0]), mm(h[1], j[1]))

# (finite root coefficients, root length, root functional, coroot, reflection)
roots = []
for i, j, kind in [(1,0,'S'), (1,1,'S'), (2,1,'S'),
                   (0,1,'L'), (3,1,'L'), (3,2,'L')]:
    a, b = 2*i-3*j, 2*j-i
    u, v = (i, 3*j) if kind == 'S' else (i//3, j)
    R = (1-u*a, -u*b, -v*a, 1-v*b)
    roots.append(((i,j), kind, (a,b), (u,v), R))

S = ((roots[5][3], roots[5][4]), (O, roots[0][4]), (O, roots[3][4]))
F = {I}
while True:
    H = F | {mm(s[1], M) for s in S[1:] for M in F}
    if H == F:
        break
    F = H
assert len(F) == 12

@cache
def length(h):
    # (3,5)/6 is interior to the fundamental alcove.
    (a,b), M = h
    x,y = mv(M, (3,5))
    x, y = x+6*a, y+6*b
    return sum(abs((c*x+d*y)//6) for _,_,(c,d),_,_ in roots)

@cache
def xmax(p):
    items = [(p,M) for M in F]
    L = max(map(length, items))
    h, = [h for h in items if length(h) == L]
    return h

@cache
def word(h):
    if h == E:
        return ()
    for i, s in enumerate(S):
        z = mul(s,h)
        if length(z) == length(h)-1:
            return (i,) + word(z)
    raise AssertionError(h)

@cache
def ideal_points(p):
    out = {O}
    for i in reversed(word(xmax(p))):
        out |= {act(S[i], u) for u in out}
    return frozenset(out)

def subword_positions(h, letters):
    positions = []
    for j, i in enumerate(letters, 1):
        z = mul(S[i], h)
        if length(z) < length(h):
            h = z
            positions.append(j)
    assert h == E
    return positions

def ws(h):
    return ''.join(map(str, word(h)))

tops = sorted((p for p in product(range(-4,5), repeat=2)
               if length((p,I)) <= 32),
              key=lambda p: (length(xmax(p)), p))
counts, defects, survivors, shortest_gaps = Counter(), Counter(), Counter(), Counter()
best = None
for lam in tops:
    W = xmax(lam)
    L = length(W)
    P = ideal_points(lam)
    line = []
    for _,_,_,(u,v),_ in roots:
        buckets = defaultdict(list)
        for a,b in P:
            buckets[u*b-v*a].append((a,b))
        line.append(buckets)
    def strings(p):
        a,b = p
        return [B[u*b-v*a] for B,(_,_,_,(u,v),_) in zip(line,roots)]
    # Each string contributes one internal reflection and one per other point.
    split = {p: (sum(map(len, strings(p)[:3])), sum(map(len, strings(p)[3:])))
             for p in P}
    q = {p: sum(split[p])-L for p in P}
    assert min(q.values()) == 0 and q[lam] == 0
    defects.update(q.values())
    pos = {p for p in P if q[p] > 0}
    counts['tops'] += 1
    counts['tops_with_positive'] += bool(pos)
    counts['pairs'] += len(P)
    counts['zero'] += len(P)-len(pos)
    top_hard = top_hit = False
    for mu in sorted(P-pos):
        above = sorted((p for p in pos if mu in ideal_points(p)),
                       key=lambda p: (length(xmax(p)),p))
        if not above:
            continue
        top_hard = True
        X = xmax(mu)
        eligible, missed = [], []
        for pts, (alpha,kind,(c,d),(u,v),R) in zip(strings(mu), roots):
            for p in pts:
                if p == mu:
                    continue
                k = (p[0]-mu[0])//u if u else (p[1]-mu[1])//v
                assert p == (mu[0]+k*u, mu[1]+k*v)
                m = c*mu[0]+d*mu[1]+k
                r = ((m*u, m*v), R)
                y = mul(r,X)
                assert y[0] == p
                if length(y) <= length(X):
                    continue
                ismax = y == xmax(p)
                row = (p, alpha, m, length(y), split[p], q[p], r in S)
                if ismax:
                    eligible.append(row)
                elif q[p] > 0:
                    missed.append(row)
        eligible.sort()
        missed.sort()
        good = [row for row in eligible if row[5] > 0]
        assert all(row[0] in above for row in good+missed)
        counts['zero_with_positive_above'] += 1
        counts['with_missed_upward_positive'] += bool(missed)
        counts['without_positive_simple_left'] += not any(row[-1] for row in good)
        survivors[len(good)] += 1
        if good:
            shortest_gaps[min(row[3]-length(X) for row in good)] += 1
        if not good:
            counts['counterexamples'] += 1
            top_hit = True
        key = (bool(good), not bool(missed), len(good), L, len(eligible), lam, mu)
        if best is None or key < best[0]:
            best = (key, lam, mu, above[0], eligible, missed, split, q)
    counts['tops_with_zero_under_positive'] += top_hard
    counts['tops_with_counterexample'] += top_hit

print("counts", dict(counts))
print("defect histogram", sorted(defects.items()))
print("number of positive eligible neighbors among nontrivial pairs", sorted(survivors.items()))
print("smallest positive eligible length gap", sorted(shortest_gaps.items()))
print("top length range", min(length(xmax(p)) for p in tops), max(length(xmax(p)) for p in tops))
if best:
    _, lam, mu, nu, eligible, missed, split, q = best
    W, X, Z = map(xmax, (lam,mu,nu))
    print("sample: coordinates, finite matrix, reduced word, length, (short,long), defect")
    for p,h in [(lam,W),(mu,X),(nu,Z)]:
        print(p, h[1], ws(h), length(h), split[p], q[p])
    print("one-based subword positions X in Z, Z in W:",
          subword_positions(X,word(Z)), subword_positions(Z,word(W)))
    print("rows: endpoint, finite root, affine level m, actual reflected length,"
          " (short,long incl. 3 internal each), defect, simple-left")
    print("ALL eligible upward:", eligible)
    print("ineligible upward with positive defect:", missed)
    print("P sorted:", sorted(ideal_points(lam)))

    # Independent check on full group elements using strong exchange.
    def full_ideal(letters):
        A = {E}
        for i in letters:
            A |= {mul(h,S[i]) for h in A}
        return A
    A = full_ideal(word(W))
    assert len(A) == 12*len(ideal_points(lam))
    assert X in full_ideal(word(Z)) and Z in A
    direct = Counter()
    direct_up = set()
    for h in A:
        letters = word(h)
        suffix = [E]
        for i in reversed(letters):
            suffix.append(mul(S[i],suffix[-1]))
        pref, deleted = E, set()
        for j,i in enumerate(letters):
            deleted.add(mul(pref,suffix[len(letters)-j-1]))
            pref = mul(pref,S[i])
        assert pref == h and len(deleted) == length(h) and deleted <= A
        direct[h] += len(deleted)
        direct.update(deleted)
        if X in deleted and h == xmax(h[0]):
            direct_up.add(h[0])
    assert direct_up == {row[0] for row in eligible}
    assert all(direct[h] == sum(split[h[0]]) for h in A)
    print("full ideal size; deletion-verified degrees at X,Z; eligible upward count:",
          len(A), direct[X], direct[Z], len(direct_up))
```
