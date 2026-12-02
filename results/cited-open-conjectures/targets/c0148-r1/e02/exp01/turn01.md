```python
from collections import Counter
from functools import cache
from itertools import permutations, accumulate
from math import comb, factorial
import numpy as np
import sympy as sp

n = 8

@cache
def parts(s, cap):
    if s == 0:
        return ((),)
    return tuple((v,) + tail for v in range(min(s, cap), 0, -1)
                 for tail in parts(s-v, v))

P = parts(n, n)
N = len(P)
assert N == 22

# [m_gamma]p_rho: assign the labelled factors to variables of prescribed capacities.
@cache
def assign(rho, caps):
    if not rho:
        return int(not any(caps))
    v = rho[0]
    return sum(assign(rho[1:], caps[:i] + (c-v,) + caps[i+1:])
               for i, c in enumerate(caps) if c >= v)

# [m_gamma]s_lam: the cells containing the largest letter form a horizontal strip.
@cache
def kostka(lam, gamma):
    if not gamma:
        return int(not lam)
    return sum(kostka(nu, gamma[:-1]) for nu in parts(sum(gamma[:-1]), n)
               if len(nu) <= len(lam) and
               all(lam[i] >= (nu[i] if i < len(nu) else 0) >=
                   (lam[i+1] if i+1 < len(lam) else 0)
                   for i in range(len(lam))))

U = sp.Matrix([[assign(rho, gamma) for rho in P] for gamma in P])
K = sp.Matrix([[kostka(lam, gamma) for lam in P] for gamma in P])
scale = factorial(n)

def int_matrix(M):
    assert all(v.is_Integer for v in M)
    return np.array([[int(v) for v in row] for row in M.tolist()], dtype=object)

mon_to_pow_scaled = int_matrix(scale * U.inv())
pow_to_schur = int_matrix(K.inv() * U)

def arrays(mu):
    D = sum(comb(v, 2) for v in mu)
    g = sum(i*v for i, v in enumerate(mu))
    B = n + g
    cells = [(i,j) for i in reversed(range(len(mu))) for j in range(mu[i])]
    index = {c:u for u,c in enumerate(cells)}
    triples, desc = [], []
    for u,(i,j) in enumerate(cells):
        w = index.get((i-1,j), n)
        triples.extend((u,index[i,jj],w) for jj in range(j+1,mu[i]))
        if i:
            desc.append((u,w,1+sum(v > j for v in mu[i+1:])))
    assert len(triples) == D and sum(l for _,_,l in desc) == g

    H = np.zeros((N, D+1, g+1), dtype=object)
    for z,gamma in enumerate(P):
        letters = tuple(i for i,v in enumerate(gamma) for _ in range(v))
        for word in set(permutations(letters)):
            x = word + (n,)  # infinity for a triple below the first row
            inv = sum((x[u]>x[v]) ^ (x[u]>x[w]) ^ (x[v]>x[w])
                      for u,v,w in triples)
            maj = sum(l for u,w,l in desc if x[u]>x[w])
            H[z,inv,g-maj] += 1
        assert H[z].sum() * sp.prod(factorial(v) for v in gamma) == scale

    R = (mon_to_pow_scaled @ H.reshape(N,-1)).reshape(H.shape)
    W = np.zeros((N,D+1,B+1), dtype=object)
    for z,rho in enumerate(P):
        p = [1]
        for v in rho:
            p = [a-b for a,b in zip(p+[0]*v, [0]*v+p)]
        for t,c in enumerate(p):
            if c:
                W[z,:,t:t+g+1] += c*R[z]
    S = (pow_to_schur @ W.reshape(N,-1)).reshape(W.shape)
    assert np.all(S % scale == 0)
    S //= scale

    lead = Counter({(0,0):1})
    for i,j in cells:
        a = mu[i]-j-1
        b = 1+sum(v>j for v in mu[i+1:])
        for (u,v),c in list(lead.items()):
            lead[u+a,v+b] -= c
    assert all(S[P.index(mu),a,b] == lead[a,b]
               for a in range(D+1) for b in range(B+1))
    # At t=q the Schur basis is orthonormal, hence P_mu=s_mu.
    for z,lam in enumerate(P):
        if lam != mu:
            diag = Counter()
            for a,b in np.ndindex(D+1,B+1):
                diag[a+b] += S[z,a,b]
            assert not any(diag.values())
    return D,B,S

def quotient(terms,D,B,m):
    v = [0]*(B*m+D+1)
    for a,b,c in terms:
        v[(B-b)*m+a] += c
    # (q-1)^8=(1-q)^8. Exact division by each linear factor.
    for _ in range(n):
        v = list(accumulate(v))
        assert v.pop() == 0
    return v

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return out

def record(st, co):
    st['polynomials'] += 1
    st['zero_polynomials'] += int(not any(co))
    st['differences'] += len(co)
    st['positive_differences'] += sum(c>0 for c in co)
    st['negative_differences'] += sum(c<0 for c in co)
    st['minimum'] = min(st['minimum'], min(co))
    st['maximum'] = max(st['maximum'], max(co))

for mu in [(3,3,2),(4,3,1)]:
    D,B,S = arrays(mu)
    stats = {k:Counter() for k in ('fixed','interior','h0_fixed','h0_interior')}
    small,old = Counter(),Counter()
    bad,actual = [],[]
    for z,lam in enumerate(P):
        terms = [(a,b,S[z,a,b]) for a,b in np.ndindex(D+1,B+1) if S[z,a,b]]
        Q = {m:quotient(terms,D,B,m) for m in range(1,D+9)}
        for m in range(1,D+1):
            v = Q[m]
            small['quotients'] += 1
            small['zero_quotients'] += int(not any(v))
            small['positive_coefficients'] += sum(c>0 for c in v)
            small['negative_coefficients'] += sum(c<0 for c in v)
            small['maximum'] = max(small['maximum'],max(v))
            actual.extend((lam,m,d,c) for d,c in enumerate(v) if c<0)

        def f(h,m,s):
            d = h*m+s
            c = sum(w*comb(u+7,7) for a,b,w in terms
                    if (u := (h-B+b)*m+s-a) >= 0)
            assert c == (Q[m][d] if d < len(Q[m]) else 0)
            if c<0:
                actual.append((lam,m,d,c))
            return c

        for h in range(B+1):
            for s in range(D):
                co = differences([f(h,m,s) for m in range(D+1,D+9)])
                record(stats['fixed'],co)
                if h == 0:
                    record(stats['h0_fixed'],co)
                elif s < 3:
                    old[max((r for r,c in enumerate(co) if c),default=-1)] += 1
                if min(co)<0:
                    bad.append((lam,h,s,co))
            # First difference in j at each i; then difference in i at each order t.
            rows = [differences([f(h,D+i+j+1,D+i) for j in range(8-i)])
                    for i in range(8)]
            co = [c for t in range(8)
                  for c in differences([rows[i][t] for i in range(8-t)])]
            assert len(co) == 36
            record(stats['interior'],co)
            if h == 0:
                record(stats['h0_interior'],co)
            if min(co)<0:
                bad.append((lam,h,'interior',co))

    print('mu,D,B:',mu,D,B)
    print('small m:',dict(small))
    print('old boundary degrees (-1=zero):',dict(old))
    for k,v in stats.items():
        print(k,dict(v))
    print('unresolved regions:',len(bad),'first:',bad[:2])
    print('actual negative values on grids:',len(actual),'first:',actual[:3])
    if bad or actual:
        import base64, zlib, json
        print('recoverable c_ab arrays (lambda order descending lex):',
              base64.b85encode(zlib.compress(json.dumps(S.tolist()).encode())).decode())
```
