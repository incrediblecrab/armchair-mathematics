```python
from math import comb, isqrt
from sympy import n_order

def red(a, f):
    while a.bit_length() >= f.bit_length():
        a ^= f << (a.bit_length() - f.bit_length())
    return a

def inverse(a, f):
    a, b, u, v = red(a, f), f, 1, 0
    while a != 1:
        assert a
        if a.bit_length() < b.bit_length():
            a, b, u, v = b, a, v, u
        k = a.bit_length() - b.bit_length()
        a ^= b << k
        u ^= v << k
    return red(u, f)

def Nrem(q, r, g, M):
    mask, d = M-1, len(g)
    def step(a):
        t = a[-1]
        return [(v-t*c) & mask for v,c in zip([0]+a[:-1], g)]
    def square(a):
        b = [0]*(2*d-1)
        for i,u in enumerate(a):
            b[2*i] += u*u
            for j in range(i):
                b[i+j] += 2*u*a[j]
        for i in range(2*d-2, d-1, -1):
            t = b[i] & mask
            if t:
                for j,c in enumerate(g):
                    b[i-d+j] -= t*c
        return [v & mask for v in b[:d]]
    a = [1]+[0]*(d-1)
    for bit in bin(q)[2:]:
        a = square(a)
        if bit == '1':
            a = step(a)
    b = a
    for _ in range(2*r):
        b = step(b)
    R = [(u+v+w-z) & mask for u,v,w,z in zip(step(b), b, step(a), a)]
    R[0] = (R[0]-2) & mask
    return R

def tree(r, maxk):
    assert n_order(2, r) == r-1
    d = 2*r-2
    f = sum(1 << j for j in range(0,d+1,2))
    base = [(f >> j) & 1 for j in range(d)]
    reps = [q for q in range(1,2*r,2) if q % r not in (0,r-1)]
    invs = {q: inverse(15 << q, f) for q in reps}
    # M(G) <= ||N||_2 / M(N/G) <= sqrt(8)/2 for a genuine unit divisor.
    bounds = [isqrt(2*comb(d,j)**2) for j in range(d)]
    nodes = [(q,base) for q in reps]
    print("r",r,"rows: (k, exponent period, tested classes, pass constant, pass bounds)",
          flush=True)
    for k in range(2,maxk+1):
        m, M, period = 1 << (k-1), 1 << k, r << (k-1)
        survivors = []
        unit = 0
        for q,g in nodes:
            R = Nrem(q,r,g,M)
            assert all(v in (0,m) for v in R)
            inv = invs[q % (2*r)]
            t = 0
            for j,v in enumerate(R):
                if v:
                    t ^= inv << j
            t = red(t,f)
            h = [c + m*((t >> j) & 1) for j,c in enumerate(g)]
            if h[0] != 1:
                continue
            unit += 1
            if all(min(c,M-c) <= B for c,B in zip(h,bounds)):
                assert not any(Nrem(q,r,h,M))
                survivors.append((q,h))
        print((k,period,len(nodes),unit,len(survivors)), flush=True)
        if not survivors:
            print("ALL admissible exponents excluded for this r", flush=True)
            break
        if k == maxk or len(survivors) > 200:
            print("sample remaining (q, centered low coefficients)",
                  [(q,[(c+m)%M-m for c in h[:5]]) for q,h in survivors[:4]],
                  flush=True)
            break
        # Since x^(2r)=1 mod (2,h), x^period=1 mod (2^(k-1),h).
        # Thus multiplying N_q+2 by x^period preserves divisibility mod 2^k.
        nodes = [(q+s,h) for q,h in survivors for s in (0,period)]

for r in (3,5,11,13,19,29):
    tree(r, 18)
```
