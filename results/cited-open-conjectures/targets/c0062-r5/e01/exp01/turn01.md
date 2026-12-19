```python
from collections import Counter
from itertools import accumulate
from math import comb, prod
from sympy import ZZ, factor
from sympy.polys.rings import ring
from sympy.utilities.iterables import multiset_permutations

R, q, t = ring("q,t", ZZ)

def partitions(n, cap):
    if n == 0:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for rest in partitions(n-i, i):
            yield (i,) + rest

def dominates(lam, mu):
    return all(sum(lam[:i]) >= sum(mu[:i]) for i in range(1, len(mu)+1))

def kostka(shape, content):
    # Schur-to-P coefficient by SSYT charge, paper §§2.9–2.10.
    if not dominates(shape, content):
        return R.zero, 0
    cells = [(r,c) for r,L in enumerate(shape) for c in range(L)]
    ix = {x:i for i,x in enumerate(cells)}
    reading = [ix[r,c] for r,L in enumerate(shape) for c in reversed(range(L))]
    w = [0]*len(cells)
    left = [ix.get((r,c-1), -1) for r,c in cells]
    above = [ix.get((r-1,c), -1) for r,c in cells]
    remaining = list(content)
    tally = Counter()

    def fill(i):
        if i == len(w):
            word = [w[j] for j in reading]
            charge = 0
            while word:
                selected = set()
                pos, index = -1, 0
                for a in range(max(word)+1):
                    j = next((h for h in range(pos+1,len(word)) if word[h] == a), None)
                    if j is None:
                        j = word.index(a)
                        index += 1
                    charge += index
                    selected.add(j)
                    pos = j
                word = [a for j,a in enumerate(word) if j not in selected]
            tally[charge] += 1
            return
        lo = max(w[left[i]] if left[i] >= 0 else 0,
                 w[above[i]]+1 if above[i] >= 0 else 0)
        for a in range(lo, len(content)):
            if remaining[a]:
                remaining[a] -= 1
                w[i] = a
                fill(i+1)
                remaining[a] += 1
    fill(0)
    return sum((v*t**d for d,v in tally.items()), R.zero), sum(tally.values())

def transformed_monomials(lam, shapes):
    # H_lambda = t^n(lambda) Htilde_lambda[X;q,1/t], via HHL.
    cells = [(r,c) for r in reversed(range(len(lam))) for c in range(lam[r])]
    ix = {x:i for i,x in enumerate(cells)}
    attacks = [(i,j) for i,(r,c) in enumerate(cells)
               for j,(s,d) in enumerate(cells) if i < j
               and (r == s or (r == s+1 and c > d))]
    vertical = [(i,ix[r-1,c],lam[r]-1-c,1+sum(L > c for L in lam[r+1:]))
                for i,(r,c) in enumerate(cells) if r > 0]
    nl = sum(r*L for r,L in enumerate(lam))
    M = {}
    for rho in shapes:
        tally = Counter()
        for w in multiset_permutations([a for a,L in enumerate(rho) for _ in range(L)]):
            a = sum(w[i] > w[j] for i,j in attacks)
            b = nl
            for i,j,arm,leg1 in vertical:
                if w[i] > w[j]:
                    a -= arm
                    b -= leg1
            assert a >= 0 and b >= 0
            tally[a,b] += 1
        M[rho] = sum((v*q**a*t**b for (a,b),v in tally.items()), R.zero)
    return M

def bfactor(mu):
    return prod((1-t**j for h in Counter(mu).values() for j in range(1,h+1)),
                start=R.one)

def binomial_check(terms, n, k, d):
    return sum(v*comb(n-1+d-k*a-b, n-1) for a,b,v in terms if k*a+b <= d)

for lam in [(3,2,1), (4,2,1), (4,3,1)]:
    n = sum(lam)
    shapes = list(partitions(n,n))
    K, ordinary = {}, {}
    for rho in shapes:
        for mu in shapes:
            K[rho,mu], ordinary[rho,mu] = kostka(rho,mu)
        assert K[rho,rho] == R.one

    M = transformed_monomials(lam,shapes)
    C, X = {}, {}
    for rho in shapes:
        C[rho] = M[rho] - sum((ordinary[s,rho]*cs for s,cs in C.items()
                               if ordinary[s,rho]), R.zero)
        assert {e:v for e,v in C[rho].items() if e[0] == 0} == dict(K[rho,lam])
    for rho in reversed(shapes):
        X[rho] = C[rho] - sum((K[rho,s]*xs for s,xs in X.items() if K[rho,s]), R.zero)
    # P_mu[X/(1-t)] = Q'_mu/b_mu, so A_mu=b_mu X_mu by (2.11)–(2.13).
    A = {mu:bfactor(mu)*X[mu] for mu in shapes}
    assert all(not A[mu] for mu in shapes if not dominates(lam,mu))
    assert A[lam] == prod((1-q**(L-1-c)*t**(1+sum(h>c for h in lam[r+1:]))
                           for r,L in enumerate(lam) for c in range(L)), start=R.one)
    assert A[(1,)*n] == q**sum(comb(L,2) for L in lam)*bfactor((1,)*n)

    targets = [mu for mu in shapes if mu != lam and dominates(lam,mu)]
    hist = Counter()
    ntests = ncoeff = npositive = nnegative = first_safe = 0
    maxdegree = 0
    example = None
    for mu in targets:
        if not A[mu]:
            continue
        terms = [(a,b,int(v)) for (a,b),v in A[mu].items()]
        D = max(b for a,b,v in terms)
        base = max(11, D+1)
        hist[base] += 1
        m = min(a for a,b,v in terms)
        assert m >= 1

        # Test the isolated first q-degree for all offsets, if the tail certifies.
        first = [int(A[mu].get((m,b),0)) for b in range(D+1)]
        endpoints = []
        for _ in range(n):
            first = list(accumulate(first))
            endpoints.append(first[-1])
        if min(first) >= 0 and min(endpoints) >= 0:
            first_safe += 1  # Beyond D each successive prefix sum stays nonnegative.
        if min(first) < 0:
            s = next(i for i,v in enumerate(first) if v < 0)
            k = max(base,s+1)
            d = m*k+s
            print("ISOLATED NEGATIVE", lam,mu,k,d,binomial_check(terms,n,k,d),
                  "terms",sorted(terms),flush=True)

        for k in (base,2*base,4*base):
            p = [0]*(1+max(k*a+b for a,b,v in terms))
            for a,b,v in terms:
                p[k*a+b] += v
            for _ in range(n):
                p = list(accumulate(p))
                assert p[-1] == 0, ("nonzero division remainder",lam,mu,k)
                p.pop()
            assert p[-1] != 0
            ntests += 1
            ncoeff += len(p)
            npositive += sum(v > 0 for v in p)
            maxdegree = max(maxdegree,len(p)-1)
            for d,v in enumerate(p):
                assert v == binomial_check(terms,n,k,d)
                if v < 0:
                    nnegative += 1
                    if nnegative == 1:
                        print("NEGATIVE CERTIFICATE",lam,mu,k,d,v,
                              "numerator (a,b,A_ab)",sorted(terms),flush=True)
            if k == base:
                a,b,v = min(terms,key=lambda e:e[2])
                if example is None or v < example[0]:
                    d = k*a+b
                    example = (v,mu,a,b,k,d,p[d] if d < len(p) else 0)
    print("lambda",lam,"strict targets",len(targets),"nonzero",sum(hist.values()),
          "K:target_count",dict(sorted(hist.items())),"quotients",ntests,
          "coefficients checked",ncoeff,"positive",npositive,"negative",nnegative,
          "max quotient degree",maxdegree,"first blocks certified for all k",first_safe,
          flush=True)
    if example:
        v,mu,a,b,k,d,normalized = example
        print("raw vs normalized:",mu,"A_ab", (a,b,v),"k,d,value",(k,d,normalized),
              "A factored:",factor(A[mu].as_expr()),flush=True)
```
