```python
from math import comb, factorial
import sympy as s

t, m = s.symbols("t m")

def flag_gammas(r):
    d = r - 1
    N = 1 << d
    L = 1 << d
    # P and D count chains ending at one fixed partial transversal or leg union.
    P, D, f, delta = ([0] * N for _ in range(4))
    P[0] = f[0] = 1
    for mask in range(1, N):
        k = mask.bit_length()
        pre = mask ^ (1 << (k - 1))
        j = pre.bit_length()
        P[mask] = comb(k, j) * P[pre]
        if k >= 2:
            D[mask] = comb(k-1, j) * (1 << j) * P[pre]
            if j >= 2:
                D[mask] += comb(k-1, j-1) * D[pre]
            f[mask] += comb(r, k-1) * D[mask]
        if k < d:
            f[mask] += comb(r, k) * (1 << k) * P[mask]
        else:
            old = comb(r, j) * P[pre]
            f[mask] += L * old
            delta[mask] = r * P[mask] - old

    for a in (f, delta):
        for i in range(d):
            b = 1 << i
            for start in range(b, N, 2*b):
                for v in range(start, start+b):
                    a[v] -= a[v-b]
    stable = [u for u in range(N//2) if not (u & (u << 1))]
    def gamma(h):
        c = [0] * (1 + d//2)
        for u in stable:
            c[u.bit_count()] += h[N-1-u]
        return c
    return gamma(f), gamma(delta)

def chow(c, d):
    return [sum(c[i]*comb(d-2*i, j-i)
                for i in range(len(c)) if 0 <= j-i <= d-2*i)
            for j in range(d+1)]

def eulerian(r):
    a = [1]
    for n in range(2, r+1):
        a = [(k+1)*(a[k] if k < n-1 else 0)
             + (n-k)*(a[k-1] if k else 0) for k in range(n)]
    return a

def variations(signs):
    a = [z for z in signs if z]
    return sum(a[i] != a[i-1] for i in range(1, len(a)))

for r in range(7, 17):
    d, g, L = r-1, (r-1)//2, 1 << (r-1)
    a, b = flag_gammas(r)
    assert chow(b, d) == eulerian(r)
    assert all(v > 0 for v in a+b)
    def G(n):
        return s.Poly.from_list([u+n*v for u,v in zip(a[::-1], b[::-1])], t, domain=s.ZZ)

    # disc_t has degree at most 2g-2 in m. Interpolate with integer differences.
    h = 2*g-2
    dif = [G(n).discriminant() for n in range(h+1)]
    disc = s.Poly(0, m, domain=s.ZZ)
    fall = s.Poly(1, m, domain=s.ZZ)
    for k in range(h+1):
        disc += fall.mul_ground(dif[0] * (factorial(h)//factorial(k)))
        fall *= s.Poly(m-k, m)
        dif = [v-u for u,v in zip(dif,dif[1:])]
    assert disc.eval(L) == factorial(h)*G(L).discriminant()
    disc = disc.primitive()[1]
    lc_zero = -s.Rational(a[-1], b[-1])
    critical = (disc * s.Poly(b[-1]*m+a[-1], m)).sqf_part()
    roots = critical.intervals(inf=0, sup=L, eps=s.Rational(1,8))
    test = {0, L//2, L}
    for ((lo, hi), _) in roots:
        test.update(n for n in range(int(s.floor(lo))-1, int(s.ceiling(hi))+2) if 0 <= n <= L)
    st = {}
    for n in sorted(test):
        p = G(n).sqf_part()
        chain = p.sturm()
        vneg = variations([s.sign(q.LC())*(-1)**q.degree() for q in chain])
        vzero = variations([s.sign(q.eval(0)) for q in chain])
        st[n] = (p.degree(), vneg, vzero)
        if vneg-vzero != p.degree():
            print("CANDIDATE r,m =", r,n, "H* ascending =",chow([u+n*v for u,v in zip(a,b)], d),
                  "Sturm =",st[n], "positive gamma coefficients", flush=True)
    print("r",r,"G0",a,"increment",b,"disc_degree",disc.degree(),
          "disc_coeffs_all_positive",all(c>0 for c in disc.all_coeffs()),
          "lc_zero",lc_zero,"critical_on_segment",roots,
          "Sturm(deg,Vneg,Vzero)",st,flush=True)
```
