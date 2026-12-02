```python
import pickle, tempfile, time
from collections import defaultdict, Counter
from math import comb, prod

with open('/tmp/mixed-fiber-types-8slql__r.pickle', 'rb') as src:
    data = pickle.load(src)

def invert(q, n, types, edges, mixed, keep):
    ranks = (7, 9, 11, 13)
    R = max(ranks)
    K = R - n
    # Evaluate at X=2^w. Every strict subspace chain extends to an ambient
    # maximal flag. Each chain weight has coefficient 1-norm <= 2^R;
    # in F*V each chain occurs at most twice (last V gap zero or positive).
    flags = prod((q**a - 1)//(q-1) for a in range(1, R+1))
    w = ((1 << (2*R+1)) * flags).bit_length()
    X = 1 << w
    groups = []
    same = []
    for a, row in enumerate(edges):
        g = defaultdict(list)
        for b, s, m in row:
            g[types[b][0], s].append((b, m))
        groups.append([(u, s, pile) for (u,s),pile in sorted(g.items())])
        same.append([(types[a][0]-u, pile) for (u,s),pile in g.items()
                     if s == 0 and u < types[a][0]])
        assert g[types[a][0], 0] == [(a, 1)]

    gauss = [[1]]
    for j in range(1,K+1):
        prev = gauss[-1]
        gauss.append([1]+[prev[i-1]+q**i*prev[i] for i in range(1,j)]+[1])
    weight = [[[gauss[j][i] * prod(q**(j-i)-q**h for h in range(s))
                if s <= j-i else 0 for s in range(n+1)]
               for i in range(j+1)] for j in range(K+1)]
    history = []
    out = {}
    want = set(mixed)
    for j in range(K+1):
        F = [0]*len(types)
        for a,(v,f,t) in enumerate(types):
            r = j+v
            if r == 0:
                F[a] = 1
                continue
            if j and not keep and not f:
                continue
            C = [0]*(r+1)
            for d, pile in same[a]:
                C[d] = sum(F[b]*m for b,m in pile)
            for i, prev in enumerate(history):
                wt = weight[j][i]
                for (u,s,_), val in zip(groups[a], prev[a]):
                    if val and wt[s]:
                        C[r-i-u] += wt[s]*val
            # F=A^{-1}, so FA=delta, with A_d=(-1)^d [d+1]_X.
            signed = [(d, c if d % 2 else -c) for d,c in enumerate(C) if c]
            num = sum((c << (w*(d+1))) - c for d,c in signed)
            F[a], rem = divmod(num, X-1)
            assert rem == 0
            if r not in ranks or a not in want:
                continue
            H = F[a] - sum(c << (w*d) for d,c in signed)
            h = tuple((H >> (w*l)) & (X-1) for l in range(r))
            assert H >> (w*r) == 0 and h == h[::-1] and h[0] > 0
            gamma = []
            for l in range((r-1)//2+1):
                gamma.append(h[l]-sum(g*comb(r-1-2*b,l-b)
                                      for b,g in enumerate(gamma)))
            assert min(gamma) >= 0
            out[r,f,t] = tuple(gamma)
        if j != K:
            history.append([[sum(F[b]*m for b,m in pile) for _,_,pile in row]
                            for row in groups])
    assert len(out) == len(mixed)*len(ranks)
    return out

results = {}
for q,n in [(3,3),(2,4)]:
    for keep in (False,True):
        start = time.monotonic()
        result = invert(q,n,*data[q],keep)
        results[q,keep] = result
        print('q,keep,polynomials,degree histogram,seconds:',q,keep,len(result),
              sorted(Counter(max(i for i,c in enumerate(g) if c)
                             for g in result.values()).items()),
              round(time.monotonic()-start,1),flush=True)
        if q == 3 and not keep:
            key = next(k for k in result if k[0]==7 and k[1].bit_count()==4
                       and k[2].bit_count()==4)
            print('Example (r,full mask,thin mask), ascending gamma:',key,result[key],flush=True)

with tempfile.NamedTemporaryFile(prefix='mixed-fiber-gamma-',suffix='.pickle',delete=False) as dst:
    pickle.dump(results,dst,protocol=5)
    print('Exact gamma table:',dst.name,flush=True)
```
