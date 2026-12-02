```python
from fractions import Fraction as F
from itertools import accumulate
from math import gcd, prod
from sympy import primerange, totient

D, QMAX = 36, 128
bound = F(89, 325)

def e_power(Q, m, n):
    # For C=E_Q^m, t*C'/C = -m * sum_{j>=1} t^j/(Q^j-1).
    inv = [None] + [F(1, Q**j - 1) for j in range(1, n + 1)]
    c = [F(1)]
    for k in range(1, n + 1):
        c.append(-F(m, k) * sum(c[k-j] * inv[j] for j in range(1, k+1)))
    return c

def direct_q4(d):
    # Subspace-lattice inclusion-exclusion on the three eigenspaces.
    # In full dimension, determinant one requires j+2k = 0 mod 3.
    a = [F((-1)**i, prod(4**h - 1 for h in range(1, i+1)))
         for i in range(d+1)]
    return sum(a[i]*a[j]*a[k] *
               (1 if i+j+k < d else 3*int((j+2*k) % 3 == 0))
               for i in range(d+1) for j in range(d+1-i)
               for k in range(d+1-i-j))

fields = set()
for p in primerange(2, QMAX+1):
    q = int(p)
    while q <= QMAX:
        fields.add(q)
        q *= int(p)

rows = {}
for q in sorted(fields):
    base = list(accumulate(e_power(q, q-1, D)))
    corrections = {
        r: [int(totient(r))*v for v in e_power(q**r, (q-1)//r, D//r)]
        for r in range(2, min(q-1, D)+1) if (q-1) % r == 0
    }
    for d in range(2, D+1):
        if d == 2 and q < 4:
            continue
        corr = sum((v[d//r] for r, v in corrections.items() if d % r == 0), F(0))
        delta = base[d] + corr
        rows[d,q] = delta
        if d in (2, 3):
            T = (q**d-1)//(q-1)
            assert delta == F(T-gcd(d,q-1), d*T)
        if q == 4 and d in (3, 9):
            assert delta == direct_q4(d)
            A, B = delta.as_integer_ratio()
            order = q**(d*(d-1)//2)*prod(q**i-1 for i in range(2,d+1))//gcd(d,q-1)
            assert order % B == 0
            print(f"(d,q)=({d},{q}): base={base[d]}, correction={corr}, delta={delta}")
            print(f"degree={(q**d-1)//(q-1)}, derangements={A*(order//B)}, "
                  f"group order={order}, 325A-89B={325*A-89*B}")

least = min(rows.values())
print("Grid:", len(rows), "simple actions; minimum:", least,
      "at", [key for key,v in rows.items() if v == least])
print("Below 89/325:", [(key,str(v)) for key,v in rows.items() if v < bound])

# Uniform lower certificates for d>=3, including parameters outside the grid.
# The unsigned coefficients of E_q^(q-1) are elementary symmetric sums
# of weights totaling 1. They decrease, so every partial alternating sum
# through d>=3 is at least the partial sum through 3.
def base3(q):
    return F(q*(q+1), 3*(q*q+q+1))

# In an order-r correction the weights total S=1/(r*(1+q+...+q^(r-1))).
# Its degree-k unsigned coefficient is <= S^k/k!. For r=2 a negative
# term requires odd k=d/2>=3. For r>=3 use S^k/k! <= S.
for q in (2, 3, 4, 5, 7):
    loss2 = F(1, 6*(2*(q+1))**3) if q % 2 else F(0)
    if q < 7:
        loss_high = sum((F(int(totient(r))*(q-1), r*(q**r-1))
                         for r in range(3,q) if (q-1) % r == 0), F(0))
        label = f"q={q}"
    else:
        # For all q>=7: sum_{r>=3} q^{-(r-1)} = 1/(q*(q-1)).
        # base3 increases with q and both loss bounds decrease.
        loss_high = F(1, q*(q-1))
        label = "q>=7"
    lower = base3(q) - loss2 - loss_high
    assert lower >= F(2,7) > bound
    print(label, "uniform d>=3 lower bound:", lower)
```
