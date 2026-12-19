```python
from itertools import product, islice
from collections import Counter
from random import Random
from sympy import Poly, symbols

def ternary_add(a, b):
    v, place = 0, 1
    while a or b:
        v += ((a % 3 + b % 3) % 3) * place
        a, b, place = a // 3, b // 3, 3 * place
    return v

def irreducibles():
    Y = symbols("Y")
    for middle in product(range(3), repeat=10):
        high = [1, *middle, 1]
        if Poly.from_list(high, gens=Y, modulus=3).is_irreducible:
            yield high[::-1]

def search(d):
    q = 3**d
    rng = Random(23000 + q)
    cut = 3**((d+1)//2)
    def table(n):
        return [[ternary_add(i, j) for j in range(n)] for i in range(n)]
    lo, hi = table(cut), table(q//cut)
    def add(a, b):
        return lo[a % cut][b % cut] + cut * hi[a // cut][b // cut]
    neg = [add(x, x) for x in range(q)]

    # Labels are base-3 coefficient vectors, lowest power of t first.
    # Choose the first relation t^d = red for which t has order q-1.
    top = q//3
    for red in range(1, q):
        if red % 3 == 0:
            continue
        corr = (0, red, neg[red])
        x, powers = 1, []
        while not powers or x != 1:
            powers.append(x)
            x = add(3*(x % top), corr[x//top])
        if len(powers) == q-1:
            break
    assert len(powers) == q-1 and len(set(powers)) == q-1
    logs = [-1]*q
    for j, x in enumerate(powers):
        logs[x] = j
    exps = powers*2
    def mul(a, b):
        return exps[logs[a]+logs[b]] if a and b else 0
    def inv(a):
        assert a
        return exps[q-1-logs[a]]

    # Polynomials in Y are constant-first; [] is zero.
    def trim(p):
        while p and not p[-1]:
            p.pop()
        return p
    def plus(a, b):
        if len(a) < len(b):
            a, b = b, a
        p = a.copy()
        for i, x in enumerate(b):
            p[i] = add(p[i], x)
        return trim(p)
    def scale(a, s):
        return [mul(x, s) for x in a] if s else []
    def minus(a, b):
        return plus(a, scale(b, 2))
    def times(a, b):
        if not a or not b:
            return []
        p = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    p[i+j] = add(p[i+j], mul(x, y))
        return trim(p)

    def peel(A, P):
        w = []
        for j in range(23, 0, -1):
            if len(A) != j//2+1 or len(P) != (j-1)//2+1:
                return None
            if j % 2:
                x = mul(P[-1], inv(A[-1]))
                P = minus(P, scale(A, x))
            else:
                x = mul(A[-1], inv(P[-1]))
                A = minus(A, [0]+scale(P, x))
            w.append(x)
        assert A == [1] and P == [] and all(w)
        return w[::-1]

    def replay(w, h):
        z = [inv(mul(x,y)) for x,y in zip(w,w[1:])]
        z.append(mul(h,inv(mul(w[-1],w[0]))))
        a,b,c,e = [1],[],[],[1]
        for x in z:
            a,b,c,e = plus([0]+a,b),scale(a,x),plus([0]+c,e),scale(c,x)
        assert plus(a,e) == [0]*23+[1]

        inc = w + [mul(x, inv(h) if i % 2 == 0 else h)
                   for i,x in enumerate(w)]
        assert len(inc) == 46 and all(inc)
        zero = (0,)*43
        L,R = [zero],[zero]
        for j,x in enumerate(inc):
            l,r = list(L[-1]),list(R[-1])
            left = j % 2 == 0
            new,fixed = (l,r) if left else (r,l)
            new[0] = add(new[0],x)
            for i in range(2,43):
                rhs = mul(r[0],l[i-2]) if i%4 >= 2 else mul(l[0],r[i-2])
                new[i] = add(rhs,neg[fixed[i]])
                if left and i == 2:
                    l[1] = l[2]
            (L if left else R).append(tuple(new))
        assert L[-1] == R[-1] == zero
        checks = []
        for k in (42,41):
            ls,rs = ([v[:k+1] for v in side[:-1]] for side in (L,R))
            bad = 0
            for j,r in enumerate(rs):
                for l in (ls[j],ls[(j+1)%23]):
                    assert l[1] == l[2] and r[1] == 0
                    for i in range(2,k+1):
                        rhs = mul(r[0],l[i-2]) if i%4 >= 2 else mul(l[0],r[i-2])
                        bad += add(l[i],r[i]) != rhs
            checks.append((k,len(set(ls)),len(set(rs)),46*(k-1),bad))
            assert checks[-1] == (k,23,23,46*(k-1),0)
        return checks

    Q = q**11
    two = (Q-1) & -(Q-1)
    odd = (Q-1)//two
    assert (q-1)%two == 0
    stats = Counter()
    for f in islice(irreducibles(), 8):
        # gcd(d,11)=1, so f remains irreducible over F_q, as does f(Y+b).
        for b in [0]+rng.sample(range(1,q),min(8,q-1)):
            F = []
            for x in reversed(f):
                F = plus(times(F,[b,1]),[x])
            assert len(F) == 12 and F[-1] == 1 and F[0]
            A = scale(F,inv(F[0]))
            stats["A"] += 1
            def reduce(p):
                p = p.copy()
                while len(p) > 11:
                    i,x = len(p)-12,neg[p.pop()]
                    for j,y in enumerate(F[:-1]):
                        p[i+j] = add(p[i+j],mul(x,y))
                    trim(p)
                return p
            def emul(u,v):
                return reduce(times(u,v))
            def epow(v,n):
                a = [1]
                while n:
                    if n & 1:
                        a = emul(a,v)
                    n //= 2
                    if n:
                        v = emul(v,v)
                return a
            Y11 = [0]*11+[1]
            y11 = reduce(Y11)
            y22 = emul(y11,y11)
            yi = scale(F[1:],neg[inv(F[0])])
            assert emul(yi,[0,1]) == [1]
            for g in rng.sample(range(1,q), min(q-1,16)):
                stats["(A,g)"] += 1
                # 4 = 1 in characteristic 3.
                disc = plus(y22,scale(yi,inv(g)))
                v = epow(disc,(odd+1)//2)
                vv = emul(v,v)
                roots = []
                # The entire 2-Sylow subgroup of F_Q^* lies in F_q^*.
                for j in range(two//2):
                    u = powers[j*((q-1)//two)]
                    if scale(vv,mul(u,u)) == disc:
                        r = scale(v,u)
                        roots = [r,scale(r,2)] if r else [[]]
                        break
                stats["square discriminants"] += bool(roots)
                successful = []
                for r in roots:
                    assert emul(r,r) == disc
                    stats["roots peeled"] += 1
                    c = scale(plus(r,y11),2)
                    P = scale(minus(Y11,c),g)
                    assert plus([1],emul([0,1],emul(c,reduce(P)))) == []
                    w = peel(A.copy(),P)
                    if w is not None:
                        checks = replay(w,g)
                        successful.append((r,w,checks))
                        stats["replayed"] += 1
                if successful:
                    r,w,checks = successful[0]
                    print("q =",q,"t^d =",red,"A =",A,"g=h =",g,"R =",r,
                          "\nw =",w,
                          "\n(k,distinct L,distinct R,incidences checked coordinatewise,violations) =",checks,
                          "\nsearch counts =",dict(stats),flush=True)
                    return
    print("RESTRICTED MISS q =",q,"counts =",dict(stats),flush=True)

for d in (2,3,5,7):
    search(d)
```
