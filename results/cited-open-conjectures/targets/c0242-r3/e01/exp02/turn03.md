```python
from math import comb, gcd, lcm
from collections import Counter

# M=m+1, s=c-a. Multiplying the two required ratios forces
# V/U = (2c+1)B / ((2a+1)A), where V=C(M+c,s), U=C(M-a-1,s),
# A=t_b-t_a, B=t_c-t_b. The numerator blocks of V and U have
# length s, and their outermost entries differ by just 2c.
#
# gcd(V,U) divides lcm(1,...,2c): at each prime power the factorial
# formula for a binomial valuation contributes 0 or 1. For p^e>2c,
# the two blocks cannot BOTH contain multiples of the first power
# of p above 2c. Thus one valuation is <= floor(log_p(2c)).
L = 1
for c in range(2, 32):
    L = lcm(L, 2*c-1, 2*c)
    for a in range(1, c):
        s = c-a
        for M in range(c+2, c+102):
            assert L % gcd(comb(M+c, s), comb(M-a-1, s)) == 0

# Consequently V <= K*4^(2c), K=(2c+1)(t_c-t_a).
# Here lcm(1,...,N)<=4^N by induction: its quotient by the lcm
# up to ceil(N/2) divides C(N,floor(N/2)), <=2^(N-1) for odd N.
#
# Also M > 2a^2 since R(a,b)>1 and
# A/M < sum log((M+u)/(M-u)) < log((2b+1)/(2a+1)) <= 2(b-a)/(2a+1).
# Summing over the entire block instead gives (t_c-t_a)/M < log K.
def check_finite():
    stats = Counter()
    unresolved = []
    for s in range(6, 8192, 2):
        stack = [(s+1, (5*s-2)//2)]  # 2c+1 < 5s by the first-ratio limit
        while stack:
            low, high = stack.pop()
            a0 = low-s
            K = (2*high+1)*s*(2*high-s+1)
            M0 = max(4098, 2*a0*a0+1, s*(2*low-s+1)//K.bit_length()+1)
            # AM-GM: s! <= ((s+1)/2)^s. Each numerator of V is >= M+a+1.
            base = 2*(M0+a0+1)//(s+1)
            if ((base.bit_length()-1)*s >= 4*high+K.bit_length()
                    or base**s > K << (4*high)):
                stats["certified blocks"] += 1
                stats["excluded (s,c)"] += high-low+1
            elif low == high:
                unresolved.append((s, low))
            else:
                mid = (low+high)//2
                stack.extend([(low, mid), (mid+1, high)])
    print("Finite gcd-bound certificate, 6 <= even s < 8192:",
          dict(stats), "unresolved count:", len(unresolved),
          "first unresolved:", unresolved[:15])
    assert stats["excluded (s,c)"] + len(unresolved) == sum(
        (5*s-2)//2-s for s in range(6, 8192, 2))

check_finite()

# Infinite tail: 8192*2^j <= s < 16384*2^j gives
# K < (5s)^3 < 2^(51+3j) <= 2^(64*2^j) <= 2^(s/128).
# Hence M > s^2/log K > 128s. If 2c <= 3s, then
# V >= (M/s)^s > 128^s, but K*4^(2c) < 2^s*4^(3s) = 128^s.
# Otherwise a>s/2, giving M> s^2/2 >=4096s; even K*4^(5s)
# is < 2048^s. These comparisons do not assume any upper bound on m.
assert (5*16384)**3 < 2**51 and 51 <= 64 and 3 <= 64
assert 2*4**3 == 128 and 2*4**5 == 2048 < 8192//2
print("Large-span comparison excludes all s >= 8192.")
```
