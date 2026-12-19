```python
def p_layers(n, a):
    p0, p1, p2 = 1, 0, 0
    for h in range(1, n):
        f, t = 1 + h*a, n - h
        p0, p1, p2 = f*p0, f*p1 + t*p0, f*p2 + t*p1
    return p0, p1, p2

def b2_product(p, q):
    return p[0]*q[2] + p[1]*q[1] + p[2]*q[0]

def positive_expansion(n, a):
    K = 1 + n*a
    G, single, one, two = 1, 0, 0, 0
    for h in range(1, n):
        f, t = 1 + h*a, n + 1 - h
        w = 2*t*f
        s = (2*t-1)*K*f + 4*a*t*f + a*K*t*(t-1)
        G, single, one, two = (G*f*f, single*f*f + s*G,
                               one*f*f + w*G, two*f*f + w*one)
    return G + single + a*K*two, G

grid = [*range(2, 65), 96, 128]
for n in grid:
    # Each unsigned product at a=b=x=1 is at most (n+3)^(2n).
    # In this base every coefficient of either unsigned b^2 layer fits one digit.
    bits = 2*n*(n+3).bit_length()
    base = 1 << bits
    p, q, r = (p_layers(n+j, base) for j in range(3))
    E, O = b2_product(p, r), b2_product(q, q)
    positive, lower = positive_expansion(n, base)
    assert E - O == positive
    def digit(v):
        return (v >> ((n-2)*bits)) & (base-1)
    D = digit(E) - digit(O)
    assert D == digit(positive) and D >= digit(lower) > 0
    if n in (2, 3, 4, 8, 16):
        print("N, E, O, signed coefficient, [a^(N-2)]G:",
              n, digit(E), digit(O), D, digit(lower))
print("Verified positive expansion at", len(grid), "parameters")
```
