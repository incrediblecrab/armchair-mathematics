```python
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd
from sympy import totient

# Bound the infinite t-tail of the SAME triple-matching search.
# If a match exists, the centered binomial differences of orders n and n-2
# both vanish. Their Fourier expressions are sum C_j*x_j^h = 0 and
# sum C_j*x_j^(h-1) = 0, with x_j=4*cos(pi*j/M)^2 and
# C_j = sum_E 2*cos(2*pi*j*r/M) - sum_O 2*cos(2*pi*j*r/M).
# C_0=0; j=M/2 has x_j=0. Reflection pairs j with M-j.
BITS = 896
S = 1 << BITS
U = 1 << 20

def atan_inv(q):
    den, k, v = q, 0, 0
    while True:
        w = S // ((2*k+1)*den)
        if not w:
            return v, k+1
        v += w if k % 2 == 0 else -w
        den *= q*q
        k += 1

a, ea = atan_inv(5)
b, eb = atan_inv(239)
piS = 16*a - 4*b
pierr = 16*ea + 4*eb

@lru_cache(None)
def cos_table(d):
    vals = []
    for r in range(d//2+1):
        x = (2*r*piS)//d
        assert 4*x <= 13*S
        w = total = S
        k = 0
        while w:
            k += 1
            w = (w*x*x)//(S*S*(2*k-1)*(2*k))
            total += -w if k & 1 else w
        # The first term has rounding error <1; from term 2 the
        # multiplier is <1, and from term 3 it is <1/2. Each term
        # error is <3, including the first omitted alternating term.
        assert 2*(3*(k+1)+pierr+1) <= U
        vals.append(2*total)
    return vals

def gap_bits(sums, d):
    vals = sorted(set(sums))
    # Every unequal pair differs by a real algebraic integer whose other
    # conjugates have absolute value <=12. Thus its absolute value is
    # at least 12^(1-deg). A gap <=6U in scaled units proves equality.
    degree = max(1, int(totient(d))//2)
    assert S > 12*U*12**(degree-1)
    gap = min((b-a-6*U for a,b in zip(vals, vals[1:]) if b-a > 6*U),
              default=S)
    return max(0, BITS+1-gap.bit_length())

@lru_cache(None)
def pooled_bits(d):
    c = cos_table(d)
    return gap_bits((x+y+z for x,y,z in combinations_with_replacement(c,3)), d)

def unit_bits(m):
    c = cos_table(m)
    return gap_bits((x+y+z for parity in (1,2)
                     for x,y,z in combinations(c[parity:m//2:2],3)), m)

def tail_start(m):
    ub = unit_bits(m)
    bound = 273
    for j in range(1, m//2-2):
        g = gcd(j,m)
        d = m//g
        # Units permute each parity's allowed radii up to sign.
        if g == 1:
            k = ub
        elif g <= 4:
            k = pooled_bits(d)
        else:
            k = (12**(max(1,int(totient(d))//2)-1)).bit_length()
        # If j is the first nonzero frequency, subtract x_(j+1)
        # times the second equation from the first. Its leading
        # coefficient has |C_j| >= 2^-k. The sum of the remaining
        # coefficient magnitudes, divided by x_j-x_(j+1), is <2*M^3
        # since x_j-x_(j+1) >=16/M^2. The remaining powers shrink by
        # at least 2^(-7*(n-2)*((j+2)^2-j^2)/M^2), using tan(y)>=y
        # and pi^2/2 > 7*log(2). With <=2 nonzero frequencies the two
        # equations are already impossible. At least one positive-x
        # frequency is nonzero, or the profile would be constant.
        cost = m*m*(k+(2*m**3).bit_length())
        rate = 7*(4*j+4)
        bound = max(bound, (cost-2*rate + 30*rate-1)//(30*rate))
    return bound, ub

for hi in range(32,385,16):
    lo = 16 if hi == 32 else hi-14
    rows = [(m,*tail_start(m)) for m in range(lo,hi+1,2)]
    print("even M",lo,hi,"no matches for all t >=",max(x[1] for x in rows),
          "max unit gap exponent",max(x[2] for x in rows),flush=True)
```
