```python
from math import comb, factorial, pi, tan
from fractions import Fraction

def level_count_row(N, i, k):
    # e even-level vertices, o odd-level vertices. Two-type plane-tree
    # Lagrange inversion gives [s^o]Phi(s)^e [s^(e-1)]Psi(s)^o / e.
    row = []
    for l in range(k + 1):
        total = 0
        for o in range(max(k, 2*l), 2*k + 1):
            e = N + 1 - o
            a, b = e - (2*i + 1), o - 2*l  # odd-outdegree counts
            u, v = (o-a)//2, (e-1-b)//2
            assert 2*u == o-a and 2*v == e-1-b and min(a,b,u,v) >= 0
            ways = comb(e,a)*comb(o,b)*comb(e-1+u,u)*comb(o-1+v,o-1)
            count, rem = divmod(ways,e)
            assert rem == 0
            total += count
        row.append(total)
    return row

def dyadic_eval(g, a, bits):
    # 2^(bits*deg G) G(-a/2^bits), using only integers.
    s = g[-1]
    for r, c in enumerate(reversed(g[:-1]), 1):
        s = -a*s + (c << (bits*r))
    return s

ms = list(range(1,33)) + [48,64]
scale = 10**6
gamma_roots = direct_coeffs = 0
for m in ms:
    k, q = 4*m, 2*m
    i = k*k*(1 << k)
    N, d = 2*(i+k), 2*k-1

    # B[h+q] = binom(i+h+d,d), -q <= h <= q.
    B = [comb(i-q+d,d)]
    for h in range(-q,q):
        val, rem = divmod(B[-1]*(i+h+d+1), i+h+1)
        assert rem == 0
        B.append(val)

    # The common positive factor binom(N-k,k-1)/k is omitted.
    g = [comb(k,2*j)*sum(comb(2*j,r)*B[q+j-r] for r in range(2*j+1))
         for j in range(q+1)]
    ref = [g[0]*comb(k,2*j)*4**j for j in range(q+1)]
    E_den = (i+1)**d
    E_num = (i+1+q)**d - E_den
    assert (E_num << (k-1)) < E_den
    assert all(abs(c-r)*E_den <= E_num*r for c,r in zip(g,ref))

    if m <= 6:
        full = []
        for c in g:
            x, rem = divmod(c*comb(N-k,k-1), k)
            assert rem == 0
            full.append(x)
        row = [sum(full[j]*comb(k-2*j,l-j)
                   for j in range(min(l,k-l)+1)) for l in range(k+1)]
        assert row == level_count_row(N,i,k)
        direct_coeffs += len(row)

    # X is a common positive multiple of b.
    X = [g[j]*factorial(j)*factorial(q-j) for j in range(q+1)]
    num, den = X[m-1]*X[m+1], X[m]**2
    assert num < den
    for j in range(1,q):
        if j != m:
            assert X[j-1]*X[j+1]*den < X[j]**2*num

    # Floating point only proposes separators; ordering and all signs
    # that certify roots are verified with integer arithmetic.
    bits = 40
    pts = [round((1 << bits)*tan(pi*l/k)**2/4) for l in range(q)]
    assert pts[0] == 0 and all(a<b for a,b in zip(pts,pts[1:]))
    assert all((-1)**l*dyadic_eval(g,a,bits)>0 for l,a in enumerate(pts))
    assert g[-1] > 0  # sign at infinity is (-1)^q
    gamma_roots += q

    if m == 1:
        print("first case: (N,i) =", (N,i), "actual gamma =", full,
              "actual row =", row)
        print("G(0), 16G(-1/4), leading coefficient =",
              (full[0],16*full[0]-4*full[1]+full[2],full[2]))
        print("exact central Newton ratio =", Fraction(num,den))
    if m in (1,2,4,8,16,32,48,64):
        triple = []
        for h in (-1,0,1):
            j = m+h
            a = 2*g[j]**2*16**max(-h,0)
            b = (g[0]*comb(q,j)*16**m)**2*16**max(h,0)
            triple.append(scale*a//b)
        print("m =", m, "floor(10^6 m(1-R_m)) =", scale*m*(den-num)//den,
              "floors of 10^6 times squared central/asymptotic ratios =", triple)

print("certified rows, distinct negative gamma roots and lifted row roots =",
      len(ms), gamma_roots, 2*gamma_roots)
print("independently matched actual row coefficients =", direct_coeffs)
```
