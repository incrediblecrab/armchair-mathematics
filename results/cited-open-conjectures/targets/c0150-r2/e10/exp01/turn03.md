```python
from functools import cache
from itertools import combinations
from math import comb

P = 998244353
groups = [
    ((41917175, 787953681), [
        "B(((((((())))())()())())()())((((((()())(())))(()()()))))",
        "U((((((()))((()))()()())()))((((())())(()())(()())))()())",
    ]),
    ((841676778, 951347127), [
        "U((((((((()()))))))())((((())(()))()))((()))(()()())(()))",
        "U(((((()()))((()))())()())(((()()()))(())())(()()())()())",
    ]),
]

def rebuild(enc):
    adj, roots, stack = [], [], []
    def join(u, v):
        adj[u].append(v)
        adj[v].append(u)
    for c in enc[1:]:
        if c == "(":
            v = len(adj)
            adj.append([])
            if stack:
                join(stack[-1], v)
            else:
                roots.append(v)
            stack.append(v)
        else:
            assert c == ")" and stack
            stack.pop()
    assert not stack and len(adj) == 28
    assert (enc[0], len(roots)) in {("U", 1), ("B", 2)}
    if len(roots) == 2:
        join(*roots)
    assert sum(map(len, adj)) == 54

    @cache
    def shape(v, parent):
        return tuple(sorted(shape(u, v) for u in adj[v] if u != parent))
    @cache
    def size(t):
        return 1 + sum(map(size, t))
    @cache
    def brackets(t):
        return "(" + "".join(sorted(map(brackets, t))) + ")"

    centroids = [v for v in range(28)
                 if max(size(shape(u, v)) for u in adj[v]) <= 14]
    assert set(centroids) == set(roots)
    if len(centroids) == 1:
        canonical = "U" + brackets(shape(roots[0], -1))
    else:
        u, v = centroids
        canonical = "B" + "".join(sorted((brackets(shape(u, v)), brackets(shape(v, u)))))
    assert canonical == enc
    return shape(roots[0], -1)

def residue(tree, q):
    inv = [0] + [pow((1 - pow(q, j, P)) % P, -1, P) for j in range(1, 29)]
    @cache
    def rooted(t):
        f = [0, 1]
        for u in t:
            s, g = rooted(u)
            h = [s] + [(-x) % P for x in g[1:]]
            out = [0] * (len(f) + len(h) - 1)
            for i, x in enumerate(f):
                for j, y in enumerate(h):
                    out[i+j] += x*y
            f = [x % P for x in out]
        return sum(x*inv[j] for j, x in enumerate(f)) % P, f
    return rooted(tree)[0]

def coefficients(tree, W):
    # At weight <= W no color exceeds W. Pack truncated polynomials into
    # integers; even unrestricted colorings have at most C(W+27,27) ways
    # at any retained weight, so no digit can carry into the next one.
    bits = comb(W + 27, 27).bit_length()
    digit = (1 << bits) - 1
    mask = (1 << ((W+1)*bits)) - 1

    @cache
    def dp(t):
        children = [dp(u) for u in t]
        fixed = []
        for c in range(W+1):
            poly = 1 << (bits*c)
            for total, by_color in children:
                poly = (poly * (total - by_color[c])) & mask
            fixed.append(poly)
        return sum(fixed) & mask, fixed

    packed = dp(tree)[0]
    return [(packed >> (bits*w)) & digit for w in range(W+1)]

def numerator(coefs):
    # Multiply by D_28, retaining all possible numerator degrees 0..378.
    out = coefs.copy()
    for j in range(1, 29):
        for i in range(len(out)-1, j-1, -1):
            out[i] -= out[i-j]
    return out

excluded = confirmed = 0
for point_pair, encodings in groups:
    for left, right in combinations(encodings, 2):
        a, b = map(rebuild, (left, right))
        assert left != right
        assert tuple(residue(a, q) for q in (3, 9)) == point_pair
        assert tuple(residue(b, q) for q in (3, 9)) == point_pair
        print("Verified canonical encodings and residues:", point_pair, left, right, flush=True)
        for W in (8, 16, 32, 64, 128, 256, 378):
            x, y = coefficients(a, W), coefficients(b, W)
            w = next((i for i in range(W+1) if x[i] != y[i]), None)
            if w is not None:
                print("Common coefficients at weights 0 through", w-1, ":", x[:w])
                print("First differing weight and exact coefficients (left, right):", w, x[w], y[w])
                excluded += 1
                break
        else:
            num = numerator(x)
            assert num == numerator(y)
            print("CONFIRMED COUNTEREXAMPLE:", left, right)
            print("Common D_28 S_T, nonzero (degree, coefficient):",
                  [(i, c) for i, c in enumerate(num) if c])
            confirmed += 1
print("Of the two pooled modular ties: excluded =", excluded, "confirmed =", confirmed)
```
