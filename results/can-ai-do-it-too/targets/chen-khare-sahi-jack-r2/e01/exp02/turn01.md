```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate
from math import comb, factorial, gcd, lcm, prod

@cache
def parts(m, cap):
    if not m:
        return ((),)
    return tuple((i,) + r for i in range(1, min(m, cap) + 1)
                 for r in parts(m-i, i))

@cache
def mon(L):
    # Power-sum coefficients of the sum over distinct ordered variable indices.
    if not L:
        return {(): 1}
    a, T = L[0], L[1:]
    out = Counter()
    for r, c in mon(T).items():
        out[tuple(sorted((a,) + r, reverse=True))] += c
    for i, t in enumerate(T):
        U = tuple(sorted(T[:i] + (a+t,) + T[i+1:], reverse=True))
        out.subtract(mon(U))
    return {r: c for r, c in out.items() if c}

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

@cache
def jacks(m, alpha):
    S = sorted(parts(m, m))  # Increasing lex order extends increasing dominance.
    weights = [alpha**len(r) * prod(j**k * factorial(k) for j,k in Counter(r).items())
               for r in S]
    J, W, norms = [], [], []
    for L in S:
        u = [mon(L).get(r, 0) for r in S]
        c = [Q(dot(u, w), h) for w,h in zip(W, norms)]
        den = lcm(*(x.denominator for x in c))
        v = [den*x for x in u]
        for x, row in zip(c, J):
            if x:
                k = x.numerator*(den//x.denominator)
                v = [s-k*t for s,t in zip(v,row)]
        g = gcd(*v)
        v = [x//g for x in v]
        w = [s*t for s,t in zip(v,weights)]
        assert all(dot(w, old) == 0 for old in J)
        J.append(v)
        W.append(w)
        norms.append(dot(w,v))
    return S, J

@cache
def gradients(m, n, alpha):
    S, J = jacks(m, alpha)
    out = {}
    for L, coeff in zip(S,J):
        value = sum(c*n**len(r) for c,r in zip(coeff,S))
        dp = [0]*(m+1)
        for c,r in zip(coeff,S):
            h = c*n**(len(r)-1)
            for i in r:
                dp[i] += h
        # -i [t^i] log(sum_j (-1)^j e_j t^j) = p_i.
        e = tuple(Q((-1)**(j-1)*sum(dp[i]*i*comb(n+i-j-1,i-j)
                                      for i in range(j,m+1)), value)
                  for j in range(1,m+1))
        assert sum(j*comb(n,j)*x for j,x in enumerate(e,1)) == m
        out[L] = e
    return out

@cache
def covers(m):
    S = sorted(parts(m,m))
    prefixes = [list(accumulate(r+(0,)*(m-len(r)))) for r in S]
    below = [{j for j in range(i) if all(x>=y for x,y in zip(p,prefixes[j]))}
             for i,p in enumerate(prefixes)]
    return [(S[i],S[j]) for i in range(len(S)) for j in sorted(below[i])
            if not any(j in below[k] for k in below[i])]

def primitive(v):
    den = lcm(*(x.denominator for x in v))
    z = [int(x*den) for x in v]
    g = gcd(*z) or 1
    return tuple(x//g for x in z), Q(g,den)

def phase_one(cols, b):
    # min sum of artificials, with an exact integer-scaled inverse of the basis.
    m, N = len(b), len(cols)
    sign = [1 if x >= 0 else -1 for x in b]
    b = tuple(s*x for s,x in zip(sign,b))
    A = [tuple(s*x for s,x in zip(sign,col)) for col in cols]
    H = [[int(i==j) for j in range(m)] for i in range(m)]
    A += [tuple(h) for h in H]
    basis = list(range(N,N+m))
    det = 1
    sizes = [max(1,max(map(abs,col))) for col in A]
    seen, bland = set(), False
    for it in range(20000):
        key = tuple(sorted(basis))
        if key in seen:
            bland = True
        seen.add(key)
        y = [sum(H[i][j] for i,k in enumerate(basis) if k>=N) for j in range(m)]
        xb = [dot(row,b) for row in H]
        assert min(xb)>=0
        if dot(y,b)==0:
            return 'inside', {k:Q(x,det) for k,x in zip(basis,xb) if k<N and x}, it
        enter, gain = None, 0
        for j,col in enumerate(A):
            r = dot(y,col) - det*(j>=N)
            if r>0 and (enter is None or r*sizes[enter] > gain*sizes[j]):
                enter, gain = j,r
                if bland:
                    break
        if enter is None:
            v = tuple(-s*t for s,t in zip(sign,y))
            g = gcd(*v)
            return 'outside', tuple(x//g for x in v), it
        h = [dot(row,A[enter]) for row in H]
        k = min((i for i in range(m) if h[i]>0),
                key=lambda i:(Q(xb[i],h[i]),basis[i]))
        p, oldrow = h[k], H[k]
        H = [oldrow if i==k else [(p*x-h[i]*t)//det for x,t in zip(row,oldrow)]
             for i,row in enumerate(H)]
        det, basis[k] = p, enter
    raise RuntimeError("phase I pivot limit")

def test(a,k,n):
    d = a*k
    L, M = (a+1,)+(a,)*(k-2)+(a-1,), (a,)*k
    assert (L,M) in covers(d)
    schur = gradients(d,n,1)
    target = tuple(x-y for x,y in zip(schur[L],schur[M]))
    rows, labels = [], []
    for m in range(2,d+1):
        G = gradients(m,n,2)
        for A,B in covers(m):
            rows.append(tuple(x-y for x,y in zip(G[A],G[B]))+(0,)*(d-m))
            labels.append((A,B))
    # Weighted Euler identity allows the first direction coordinate to be fixed to zero.
    cols, factors = zip(*(primitive(r[1:]) for r in rows))
    b, f = primitive(target[1:])
    status, w, it = phase_one(cols,b)
    print("a,k,n =", (a,k,n), "covers =", len(rows), status, "pivots =", it)
    if status == 'outside':
        v = (0,)+w
        scores = [dot(v,r) for r in rows]
        obj = dot(v,target)
        assert min(scores)>=0 and obj<0
        print("integer e-direction",v,"target",obj)
        for m in range(2,d+1):
            t = [s for s,(A,B) in zip(scores,labels) if sum(A)==m]
            print("degree/count/zeros/min",m,len(t),t.count(0),min(t))
    else:
        z = {i:x*f/factors[i] for i,x in w.items()}
        assert all(x>0 for x in z.values())
        assert all(sum(x*rows[i][j] for i,x in z.items())==target[j] for j in range(d))
        print("exact positive support (upper, lower):", [labels[i] for i in sorted(z)])
        if d==6:
            print("weights in that order:", " ".join(str(z[i]) for i in sorted(z)))
    print(flush=True)

for a,k in [(2,3),(2,4),(3,3),(3,4)]:
    for n in (a*k,2*a*k):
        test(a,k,n)
```
