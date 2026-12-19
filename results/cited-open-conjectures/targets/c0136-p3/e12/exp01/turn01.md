```python
from itertools import product
from math import factorial, prod

target = (5, 6, 6)
times = (7, 8, 9)
L = 16
M = 7**L
scale = {j: 4**j * prod(range(1, 2*j, 2)) for j in times}

# Substitute t_j = scale[j] s_j. The scaled diagonal resolvent H_j
# is 4^j (2j-1)!! R_j, so the string equation is u = x + sum s_j H_j.
profiles = list(product(*(range(n + 1) for n in target)))
idx = {a: i for i, a in enumerate(profiles)}
splits = [[idx[b] for b in product(*(range(n + 1) for n in a))]
          for a in profiles]
stride = (49, 7, 1)
size = len(profiles)

# Pack genus polynomials in base 2^128. Before reduction, a convolution
# digit is bounded by 2*18*294*44*M^2 plus a differentiation term.
W = 128
mask = (1 << W) - 1
assert 2*18*294*44*M*M + 130*M < 1 << W

def reduce_digits(z):
    out = shift = 0
    while z:
        out |= ((z & mask) % M) << shift
        z >>= W
        shift += W
    return out

def dx(z, degree):
    out = shift = 0
    while z:
        assert degree >= 0
        out |= ((z & mask) * degree) << shift
        z >>= W
        shift += W
        degree -= 3
    return out

U = [0]*size
B = [[0]*size for _ in range(19)]
H = [[0]*size for _ in range(10)]
H[0][0] = 1

for m, a in enumerate(profiles):
    weight = sum((j-1)*n for j, n in zip(times, a))
    sp = splits[m]
    U[m] = reduce_digits(int(m == 0) + sum(
        H[j][m-d] for j, d, n in zip(times, stride, a) if n))
    B[2][m] = reduce_digits(2*U[m])

    # Riccati form: B_2=2u, B_k=eps*d_x B_{k-1}+sum_{i+j=k} B_i B_j.
    # B_k digit h carries eps^(2h+k%2); homogeneity fixes its x-degree.
    for k in range(3, 19):
        v = k-1
        z = dx(B[v][m], weight + (v-3*(v % 2))//2) << (W*(v % 2))
        for i in range(2, k//2 + 1):
            j = k-i
            term = sum(B[i][r]*B[j][m-r] for r in sp)
            z += (term * (1 if i == j else 2)) << (W*((i % 2)*(j % 2)))
        B[k][m] = reduce_digits(z)

    # sum H_j y^j = 1 / (1 - 2 sum B_{2j} y^j), j>=1 in the denominator.
    for j in range(1, 10):
        z = B[2*j][m]
        for i in range(1, j):
            z += sum(B[2*i][r]*H[j-i][m-r] for r in sp)
        H[j][m] = reduce_digits(2*z)

def jet(d):
    ans = []
    for m, (a, b, c) in enumerate(profiles):
        k = 1 + 6*a + 7*b + 8*c - d
        ans.append(0 if k < 0 or k % 3 else
                   factorial(d)*((U[m] >> (W*(k//3))) & mask) % M)
    return ans

u, ux, uxx, u4 = map(jet, (0, 1, 2, 4))
def mul(A, B):
    return [sum(A[r]*B[m-r] for r in sp) % M for m, sp in enumerate(splits)]

# At x=0 the target degree forces genus 41 in every density term.
terms = [48*mul(mul(u, u), u)[-1], 6*mul(ux, ux)[-1],
         24*mul(u, uxx)[-1], u4[-1]]
V = sum(terms) % M
D = 144*prod(scale[j]**n for j, n in zip(times, target))
labels = prod(map(factorial, target))
den = D*97*98

# Check the normalization against <tau_7>_3 = 1/(24^3 3!).
m = idx[(1, 0, 0)]
assert (12*ux[m] + u4[m] - 5*scale[7]*pow(96, -1, M)) % M == 0
assert D % 7**17 == 0 and D//7**17 % 7 != 0
assert den % 7**19 == 0 and den//7**19 % 7 != 0
assert V % 7**5 == 0

print("144 * product(scale_j^n_j) times the four density terms mod 7^16:",
      [z % M for z in terms])
print("V = 144 * product(scale_j^n_j) * K mod 7^16:", V)
print("7^12 K mod 7:", V//7**5 * pow(D//7**17, -1, 7) % 7)
if V:
    w = 0
    while V % 7**(w+1) == 0:
        w += 1
    modulus = 7**(L-w)
    unit = V//7**w * labels * pow(den//7**19, -1, modulus) % modulus
    print("v7(I):", w-19, "; 7^(-v7(I)) I mod", modulus, "=", unit)
else:
    print("v7(I) >=", L-19)
```
