```python
from itertools import product
from sympy import symbols, expand

# Audit the autocorrelation equality used to eliminate F. In this calculation
# addition denotes multiplication of nonzero autocorrelations. A suffix 3
# means dilation of the exponents, NOT three times the group element.
f, l, v, d, m, n, f3, l3, v3, g3 = symbols("f l v d m n f3 l3 v3 g3")
# f,l,v are norms of F,L_2*,H_-1; d,m,n are norms of D,M_5,M_-5.
# Norm(T)=T T*. Norm(U^2)=Norm(V^2), and C is a singleton. Therefore:
# K_5=0 gives m=n; H_-3 has norm l and H_2 has norm f.
k5 = m - n
sneg3 = 2*l - d - m
spos2 = 2*f - d - n
assert expand(spos2 - sneg3 - k5 - 2*(f-l)) == 0
# So the two norms have equal squares, hence are equal in the domain.
# H_-1 and L_2* both have norm Norm(t_1) Norm(U^2), so v=l=f.
sneg1 = v3 - d - l
column = g3 - d - f
assert expand(column - sneg1 + (f-l) + (v3-f3) - (g3-f3)) == 0
print("Norm certificate: 2(f-l)=row(2)-row(-3)-row(K5); v=l=f; g3=f3.")
print("Dilation injective: G G* = F F* is necessary.")

# Check this input to the elimination directly at the two ends of the masks.
# Reverse both supports in h, so the two autocorrelations are multiplied by
# the same X^h and have only nonnegative exponents. Set the smaller of the
# first and last gaps of E to 1 (exact rescaling). By the first computation,
# each end gap of F is twice the corresponding gap of E; G is their union.
for e_order in ("left smaller", "right smaller", "equal"):
    left = {0, 1} if e_order != "right smaller" else {0}
    right = {0, 1} if e_order != "left smaller" else {0}
    g1 = sum(x+y == 1 for x, y in product(left, right)) % 2
    f1 = 0
    print(e_order, "coefficients at 1 (F reverseF, G reverseG):", (f1, g1))
    assert (f1 == g1) == (e_order == "equal")

# Equal end gaps: through 2, both F and reverseF contain exactly 0,2.
# Both G and reverseG contain 0,1,2 and may have arbitrarily many additional
# real exponents in (1,2). Use exact interval endpoints, not sampled heights.
cells = {"0": (0, 0, True), "1": (1, 1, True),
         "(1,2)": (1, 2, False), "2": (2, 2, True)}
def can_sum_to(x, y, t):
    lo, hi, closed = cells[x]
    lb, ub, both = cells[y]
    return lo+lb < t < hi+ub or (closed and both and t in (lo+lb, hi+ub))

for name, allowed in [("F", ("0", "2")), ("G", tuple(cells))]:
    pairs = [(x, y) for x, y in product(allowed, repeat=2) if can_sum_to(x, y, 2)]
    assert all(cells[x][2] and cells[y][2] for x, y in pairs)
    print(name, "coefficient at 2:", len(pairs) % 2, "forced pairs:", pairs)
    assert len(pairs) == {"F": 2, "G": 3}[name]
```

