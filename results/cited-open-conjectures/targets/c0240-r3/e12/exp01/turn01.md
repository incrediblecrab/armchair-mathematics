```python
from collections import Counter
from math import comb

# A bad root gives A-T inside D with |A|+|T| >= d+2. For its
# Kneser stabilizer H of order h, write |A-T|=mh and d=mh+r.
# Kneser gives |(A+H)\A| + |(T+H)\T| <= h-r-2.
# Thus D has exactly m full H-fibres, and a bad root's X-fibre
# has at least r+2 points. Conversely, for any such fibre take
# A=X intersect that fibre and T all mh shifts carrying a full
# D-fibre there. This witnesses failure for every root in A.

def support_count(h, k, r, size):
    p = Counter({0: 1})
    for _ in range(k):
        q = Counter()
        for a, v in p.items():
            for j in (0, *range(r + 2, h + 1)):
                if a + j <= size:
                    q[a + j] += v * comb(h, j)
        p = q
    return p[size]

for n, p, q in [(33, 3, 11), (35, 5, 7)]:
    # Full fibres in different directions meet in one point. Check
    # their union is already too big for simultaneous bad directions.
    for m in range(1, q):
        for v in range(1, p):
            assert m*p + v*q - m*v > min(m*p+p-2, v*q+q-2)
    total = sum(comb(n, d)*comb(n, d+2) for d in range(n-1))
    failed = 0
    for h in (p, q):
        k = n // h
        objects = pairs = 0
        for m in range(1, k):
            for r in range(h-1):
                d = m*h+r
                nd = comb(k, m)*comb(n-m*h, r)
                objects += nd
                pairs += nd*support_count(h, k, r, d+2)
        failed += pairs
        print("n,h,structured_D,all_roots_fail_pairs:", n,h,objects,pairs)
    print("n,total_DX,some_root_passes,all_roots_fail:", n,total,total-failed,failed)

# Direct colour test for all remaining supports, factored into fibres.
# In each occupied X-fibre U, |U|=s >= r+2. A non-full D-fibre
# with the largest number of extras has some local deletion mask P
# of size l. Every other non-full fibre has at most
# b=min(l,s-2-l) extras. Require every U\(P+t) nonmonochromatic
# and every colour class of size <= s-b-1. The latter handles ALL
# other fibres regardless of the positions of their extras.
def rot(v, t, h):
    return ((v << t) | (v >> (h-t))) & ((1 << h)-1)

def necklaces(h):
    out = []
    for z in range(1 << h):
        orbit = {rot(z,t,h) for t in range(h)}
        if z == min(orbit):
            out.append((z,len(orbit)))
    return out

def find_coloring(U, edges, h, cap):
    es = sorted(set(edges), key=lambda e:(e.bit_count(),e))
    es = [e for i,e in enumerate(es) if not any((f&e)==f for f in es[:i])]
    pts = sorted((1<<i for i in range(h) if U>>i&1),
                 key=lambda x:-sum(1<<(h-e.bit_count()) for e in es if e&x))
    parts = [0,0,0]
    def visit(i):
        if i == len(pts):
            return tuple(parts)
        x = pts[i]
        for j in sorted(range(3),key=lambda j:parts[j].bit_count()):
            a = parts[j]
            if j and not a and 0 in parts[:j]:
                continue
            if a.bit_count() >= cap:
                continue
            v = a|x
            if any(e&v == e for e in es if e&x):
                continue
            parts[j] = v
            ans = visit(i+1)
            if ans is not None:
                return ans
            parts[j] = a
        return None
    return visit(0)

for h in (3,5,7,11):
    reps = necklaces(h)
    cases = raw = 0
    balance_slack = Counter()
    for P, np in reps:
        l = P.bit_count()
        shifts = [rot(P,t,h) for t in range(h)]
        for U, nu in reps:
            s = U.bit_count()
            if s < l+2:
                continue
            cases += 1
            raw += np*nu
            cap = s-min(l,s-2-l)-1
            edges = [U & ~v for v in shifts]
            balanced = (s+2)//3
            for c in range(balanced,cap+1):
                cols = find_coloring(U,edges,h,c)
                if cols is not None:
                    break
            else:
                raise RuntimeError(("local certificate failed; NOT a counterexample",h,P,U,cap))
            assert (cols[0]|cols[1]|cols[2]) == U
            assert sum(v.bit_count() for v in cols) == s
            assert max(v.bit_count() for v in cols) <= cap
            assert all(sum(bool(e&v) for v in cols)>=2 for e in edges)
            balance_slack[c-balanced] += 1
    assert raw == sum(comb(h,s)*sum(comb(h,l) for l in range(s-1))
                      for s in range(2,h+1))
    print("h,rotation_rep_tests,labelled_tests,min_cap_minus_balanced:",h,cases,raw,dict(balance_slack))

# Full-size sharp examples. The two-point traces on fibre 1 contain
# an odd cycle, so two colours are impossible. Check all n full
# traces against all three nonzero codewords, without fibre reduction.
for n,h in [(33,11),(35,7)]:
    k = n//h
    X = sum(1<<i for i in range(n) if i%k in (0,1))
    D = X & ~((1<<1)|(1<<(1+k)))
    E = [X & ~rot(D,t,n) for t in range(n)]
    def word(u):
        z = 0
        for x in range(n):
            if X>>x&1:
                j = x//k
                col = 3 if j==h-1 else 1+j%2
                if (u&col).bit_count()%2:
                    z |= 1<<x
        return z
    words = [word(u) for u in range(4)]
    assert len(set(words))==4 and words[1]^words[2]==words[3]
    assert all(w&e for w in words[1:] for e in E)
    assert {rot((1<<1)|(1<<(1+k)),j*k,n) for j in range(h)} <= set(E)
    assert X.bit_count()==D.bit_count()+2 and D&~X==0
    print("sharp n,Dmask,Xmask,codewords,trace_sizes,exact_optimum:",
          n,D,X,words,dict(sorted(Counter(e.bit_count() for e in E).items())),1<<D.bit_count())
```
