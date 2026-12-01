```python
from math import comb, gcd
from collections import Counter
import sympy as sp

def gamma(H):
    d = len(H) - 1
    R = H[:]
    G = []
    for k in range(d // 2 + 1):
        a = R[k]
        G.append(a)
        for j in range(d - 2*k + 1):
            R[k+j] -= a * comb(d-2*k, j)
    assert not any(R)
    return tuple(G)

def single(n, s):
    # F contains i points on the marked line and j off it; s=0 is uniform.
    b = n-s
    def rk(a, c):
        return min(3, min(2, a) + c)
    states = []
    for i in range(s+1):
        for j in range(b+1):
            a, c = s-i, b-j
            u = rk(a, c)
            if (a and rk(a-1, c) != u) or (c and rk(a, c-1) != u):
                continue
            r = i+j-3+u
            F = [0]*(r+1)
            if not (i or j):
                F[0] = 1
            else:
                for p, q, v, P in states:
                    if p > i or q > j:
                        continue
                    d = r-v
                    assert d > 0
                    m = (-1)**(d+1)*comb(i,p)*comb(j,q)
                    for k, z in enumerate(P):
                        for l in range(d+1):
                            F[k+l] += m*z
            states.append((i,j,r,F))
    r = n-3
    H = [0]*(r+1)
    for i,j,v,P in states:
        d = r-v
        m = (-1)**d * comb(s,i)*comb(b,j)
        for k,z in enumerate(P):
            H[k+d] += m*z
    assert H.pop() == 0 and H == H[::-1]
    return gamma(H)

def uniform_check(n):
    r = n-3
    H = [comb(n-1,r-1)] + [0]*(r-1)
    A = [1]
    for j in range(r-1):
        m = comb(n,j)*comb(n-j-1,r-j-1)
        for k,z in enumerate(A):
            for l in range(1,r-j):
                H[k+l] += m*z
        B = [0]*(j+1)
        for k,z in enumerate(A):
            B[k] += (k+1)*z
            if k < j:
                B[k+1] += (j-k)*z
        A = B
    return gamma(H)

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def primitive(a):
    g = gcd(*a) if a else 1
    return [v//g for v in a] if g > 1 else a

def sturm(g):
    a = trim(list(g))
    if not a:
        return None
    zero = 0
    while not a[0]:
        zero += 1
        a.pop(0)
    deg = len(a)-1
    a = primitive(a)
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        if len(b) == 1:
            break
        c = a[:]
        u = abs(b[-1])
        sign = 1 if b[-1] > 0 else -1
        while len(c) >= len(b):
            shift = len(c)-len(b)
            v = sign*c[-1]
            c = [u*z for z in c]
            for i,z in enumerate(b):
                c[shift+i] -= v*z
            trim(c)
        a,b = b,primitive([-z for z in c])
    if len(seq[-1]) > 1:
        t = sp.Symbol('t')
        P = sp.Poly.from_list(list(reversed(seq[0])),gens=t).sqf_part()
        _, sf, vneg, vzero, _ = sturm(tuple(map(int,reversed(P.all_coeffs()))))
        return deg,sf,vneg,vzero,zero
    def variations(xs):
        ss = [z > 0 for z in xs if z]
        return sum(a != b for a,b in zip(ss,ss[1:]))
    return (deg,deg,variations(p[-1]*(-1)**(len(p)-1) for p in seq),
            variations(p[0] for p in seq),zero)

assert sturm((4,4,1)) == (2,1,1,0,0)
assert sturm((1,0,1))[2:4] == (1,1)
assert sturm((0,-1,1))[2:] == (1,1,1)

for n in range(10,17):
    U = single(n,0)
    assert U == uniform_check(n)
    D = {s:tuple(v-u for v,u in zip(single(n,s),U)) for s in range(3,n-1)}
    cost = {s:comb(s,2) for s in D}
    ext = {s:comb(s-1,2) for s in D}
    tally, cert = Counter(), Counter()
    witnesses = []
    unresolved = []
    def visit(h, g, budget, extused):
        big = bool(h and h[0] >= 4)
        fits = not h or extused-ext[h[0]] <= comb(n-h[0],2)
        st = sturm(g)
        passed = st is not None and st[2]-st[3] == st[1]
        tally[big,fits,passed] += 1
        if fits:
            cert[st] += 1
        if not passed:
            if len(witnesses) < 2:
                witnesses.append((h,g,st))
            if fits:
                unresolved.append((h,g,st))
        for s in range(3,(h[-1] if h else n-2)+1):
            if cost[s] > budget:
                break
            visit(h+(s,), tuple(a+b for a,b in zip(g,D[s])),
                  budget-cost[s],extused+ext[s])
    visit((),U,comb(n,2),0)
    print("n",n,"uniform G",U,"one (n-2)-line G",tuple(a+b for a,b in zip(U,D[n-2])))
    print("counts (has_line>=4, outside_pair_bound_pass, Sturm_pass):",dict(sorted(tally.items())))
    print("outside-bound survivors (degree after stripping t, squarefree degree, V(-inf), V(0), ord_t):",dict(cert))
    print("sample failures (line sizes, ascending G, Sturm):",witnesses)
    print("unresolved packing cases:",len(unresolved),unresolved[:5],flush=True)
```
