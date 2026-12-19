```python
from itertools import permutations, product, accumulate, groupby
from collections import Counter
import sympy as sp

I = range(6)
W = [(w, (-1)**sum(w[i] > w[j] for i in I for j in range(i+1, 6)))
     for w in permutations(I)]
x = sp.Symbol("q")

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def divide(a, b):
    assert b and b[-1] == 1
    r = a[:]
    z = [0]*max(0, len(r)-len(b)+1)
    nz = [(j, c) for j, c in enumerate(b) if c]
    for i in reversed(range(len(z))):
        c = z[i] = r[i+len(b)-1]
        if c:
            for j, v in nz:
                r[i+j] -= c*v
    return trim(z), trim(r)

def ranges(ds):
    return [(g[0], g[-1]) for _, it in groupby(enumerate(ds), lambda z: z[1]-z[0])
            for g in [[d for _, d in it]]]

def run(h, k):
    la = (2*h, h, h, h, h, 2)
    mu = (2*h+1, h+1, h, h, h-1, 1)
    bounds = [a-b for a,b in zip(accumulate(mu), accumulate(la))][:-1]
    states = set()
    for u in product(*(range(b+1) for b in bounds)):
        u = (0, *u, 0)
        v = tuple(la[i]+u[i+1]-u[i] for i in I)
        if all(v[i] >= v[i+1] for i in range(5)):
            states.add(v)

    hooks = [a-j+k*(1+sum(b >= j for b in mu[i+1:]))
             for i,a in enumerate(mu) for j in range(1,a+1)]
    top = [1]
    for r in hooks:
        t = [0]*(len(top)+r-1)
        for i,c in enumerate(top):
            for j in range(r):
                t[i+j] += c
        top = t
    D = len(top)-1
    M = {mu:top}
    em = [mu[i]+k*(5-i) for i in I]
    weyl = Counter()
    endfixed = Counter()
    for v in sorted(states, reverse=True):
        if v == mu:
            continue
        ev = [v[i]+k*(5-i) for i in I]
        den = [em.count(j)-ev.count(j) for j in range(max(em+ev)+1)]
        trim(den)
        rhs = [0]*(D+max(em)+6)
        grouped = {}
        # Delta*A_i = Delta(x_1,...,t*x_i,...,x_6).
        for w, sign in W:
            eta = tuple(v[i]+w[i]-i for i in I)
            beta = tuple(sorted(eta, reverse=True))
            if beta not in states:
                continue
            if v == la:
                weyl[beta] += sign
                if w[0] == 0 and w[5] == 5:
                    endfixed[beta] += sign
            if w == tuple(I):
                continue
            assert beta in M
            B = grouped.setdefault(beta, Counter())
            for i in I:
                B[eta[i]+k*(5-w[i])] += sign
                B[em[i]] -= sign
        for beta, B in grouped.items():
            for j, c in B.items():
                if c:
                    for i, a in enumerate(M[beta]):
                        rhs[i+j] += c*a
        M[v], rem = divide(trim(rhs), den)
        assert not rem and len(M[v]) == D+1 and M[v] == M[v][::-1], (h,k,v)

    swap = (2*h, h+1, h, h, h-1, 2)
    F = [sum(c*M[b][d] for b,c in weyl.items() if c) for d in range(D+1)]
    partial = [a-3*b for a,b in zip(M[la], M[swap])]
    deficit = [d for d in range(D+1) if partial[d] < 0]
    pos = [d for d,a in enumerate(F) if a > 0]
    neg = [d for d,a in enumerate(F) if a < 0]
    print("\nCASE",h,k,"states",len(states),"nominal degree",D,
          "positive",ranges(pos),"negative",ranges(neg),"deficit",ranges(deficit))
    assert F == F[::-1]
    print("first coefficients",F[:10],"middle",F[D//2],"sum",sum(F))
    if neg:
        print("NEGATIVE WITNESS",mu,la,k,neg[0],F[neg[0]])
    if deficit:
        d0 = next((d for d in deficit if F[d] != 0), deficit[0])
        for d in sorted({deficit[0], d0, deficit[len(deficit)//2]}):
            fixed = sum(c*M[b][d] for b,c in endfixed.items())
            print("degree, identity, tripled, other end-fixed, endpoint-moving, total:",
                  d,M[la][d],-3*M[swap][d],fixed-partial[d],F[d]-fixed,F[d])
        if h == 3 and k == 2:
            print("weight detail at degree",d0,
                  "(sorted weight minus lambda, signed multiplicity, signed contribution)")
            for b,c in sorted(weyl.items(),reverse=True):
                if c:
                    print(tuple(b[i]-la[i] for i in I), c, c*M[b][d0])
        if len(deficit) <= 16:
            print("all deficit totals",[(d,F[d]) for d in deficit])

    # Exact compact encoding of every signed total:
    # F = top * q^v * R * product_j [j]_q^e_j.
    if any(F):
        v = next(i for i,c in enumerate(F) if c)
        R = trim(F[v:])
        limit = 2*max(hooks)+6
        e = {}
        for j in range(2,limit+1):
            phi = list(map(int, reversed(sp.cyclotomic_poly(j,x,polys=True).all_coeffs())))
            b = -sum(r % j == 0 for r in hooks)
            while len(R) >= len(phi):
                z,rem = divide(R,phi)
                if rem:
                    break
                R = z
                b += 1
            e[j] = b
        for j in range(limit,1,-1):
            e[j] -= sum(e[m] for m in range(2*j,limit+1,j))
        assert R == R[::-1]
        print("v",v,"[j] exponents relative to top",[(j,a) for j,a in e.items() if a],
              "deg R",len(R)-1,"palindromic R lower half",R[:(len(R)+1)//2])

for h in (3,4,5):
    for k in (2,3):
        run(h,k)
```
