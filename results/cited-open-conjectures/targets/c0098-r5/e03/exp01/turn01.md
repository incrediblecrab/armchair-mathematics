```python
from itertools import combinations, permutations, product
import sympy as sp

X, Y, n = sp.symbols("X Y n")
m = sp.symbols("m", integer=True, positive=True)
Q = (Y**m - X**m) / (Y - X)
assert sp.simplify((Y - X) * (Y**m + X*Q) - (Y**(m+1) - X**(m+1))) == 0
assert sp.simplify(X * m * X**(m-1) - (m+1)*X**m + X**m) == 0
# Thus for the monomial X^m, deleting the diagonal gives
# H_1=n-1 and H_{m+1}=S_m+X H_m-X^m, where S_j=sum_i x_i^j.
S = (n,) + sp.symbols("S1:17")
for k in range(1, 17):
    q, rem = sp.div(Y**k - X**k, Y-X, Y)
    assert rem == 0
    qy = sp.Poly(q, Y)
    H = sum(c*S[j] for (j,), c in qy.terms()) - q.subs(Y, X)
    expected = (n-k)*X**(k-1) + sum(S[j]*X**(k-1-j) for j in range(1, k))
    assert sp.expand(H - expected) == 0
    assert sp.Poly(H, X).LC() == n-k
print("Symbolic recurrence verified; independent divided-difference expansions agree for m=1..16.", flush=True)

def experiment(p):
    B = 2*p-1
    pts = {(x*B+y)*B+z: (x,y,z) for x,y,z in product(range(p), repeat=3)}
    inv = [0] + [pow(x,-1,p) for x in range(1,p)]

    def normalized(v):
        a,b,c = (u % p for u in v)
        h = inv[a or b or c]
        assert h
        return (a*h % p, b*h % p, c*h % p)

    # Signed coordinate differences lie in [1-p,p-1]^3; balanced base B
    # indexes them injectively, including when Python wraps negative indices.
    lut = [0] * B**3
    for a,b,c in product(range(1-p,p), repeat=3):
        if a or b or c:
            x,y,z = normalized((a,b,c))
            idx = y*p+z if x else p*p+z if y else p*p+p
            lut[(a*B+b)*B+c] = 1 << idx

    orbits = {}
    for t in range(2,p):
        orbit = sorted({(c-a)*inv[(b-a) % p] % p
                        for a,b,c in permutations((0,1,t))})
        orbits[orbit[0]] = orbit
    assert sorted(u for orbit in orbits.values() for u in orbit) == list(range(2,p))

    for t, orbit in sorted(orbits.items()):
        seed = (0, B*B, t*B*B, B, 1)
        D = 0
        for a,b in combinations(seed,2):
            D |= lut[b-a]
        assert D.bit_count() == 8

        accepted = [0]*(p+1)
        tested = [0]*(p+1)
        accepted[5] = 1
        tail = []
        for v in sorted(pts.keys() - set(seed)):
            tested[6] += 1
            M = D
            for u in seed:
                M |= lut[v-u]
            if M.bit_count() <= p:
                tail.append((v,M))

        def extend(chosen, tail):
            k = len(chosen)+1
            accepted[k] += len(tail)
            if k == p:
                for v,M in tail:
                    A = [pts[u] for u in (*chosen,v)]
                    dirs = sorted({normalized(tuple(y-x for x,y in zip(a,b)))
                                   for a,b in combinations(A,2)})
                    det = int(sp.Matrix([A[i] for i in (1,3,4)]).det()) % p
                    assert len(set(A)) == p and det == 1 and len(dirs) == M.bit_count() <= p
                    print("SURVIVOR", p,t,A,"det",det,"directions",dirs,flush=True)
                return
            tested[k+1] += len(tail)*(len(tail)-1)//2
            for i,(v,M) in enumerate(tail):
                nxt = []
                for j in range(i+1,len(tail)):
                    w,N = tail[j]
                    # M and N already include every difference except w-v.
                    U = M | N | lut[w-v]
                    if U.bit_count() <= p:
                        nxt.append((w,U))
                if nxt:
                    extend((*chosen,v), nxt)

        extend(seed,tail)
        print("p",p,"t",t,"orbit",orbit,
              "accepted[size 5..p]",accepted[5:],
              "tested[size 6..p]",tested[6:],
              "completions",accepted[p],flush=True)

for p in (11,13):
    experiment(p)
```
