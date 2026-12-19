```python
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import prod

@cache
def gl(d):
    return prod((1 << d) - (1 << i) for i in range(d))

def exact_delta(m):
    # Mark U <= T <= Fix(h), Q|U=0, dim U=u, dim(T/U)=j.
    # By Witt extension, the expected number of these flags is the number
    # of embeddable quadratic forms on a marked basis of T, divided by
    # |GL(u,2)| |GL(j,2)| 2^(uj), the number of adapted bases per flag.
    masses = []
    for u in range(m):
        types = {(0, u, 1): 1}
        exact_fix = Fraction()
        for j in range(2*m-u+1):
            total = sum(types.values())
            if u+j <= m-1:
                assert total == 2**(u*j+j*(j+1)//2)
            mu = (-1)**j * 2**(j*(j-1)//2)
            exact_fix += Fraction(mu*total, gl(u)*gl(j)*2**(u*j))
            nxt = defaultdict(int)

            def add(s, r, sign, count):
                if count and s+r+(sign == 1) <= m:
                    nxt[s,r,sign] += count

            # Extend by one basis vector e. Each extension specifies Q(e)
            # and the functional B(e,-). Here 2s is the polar rank, r its
            # nullity, and sign=0 means Q is nonzero on the radical.
            for (s,r,sign), count in types.items():
                a = count * 2**(2*s)
                add(s,r+1,sign,a)
                add(s,r+1,0,a)
                if r and sign:
                    add(s+1,r-1,sign,2*a*(2**r-1))
                elif r:
                    add(s+1,r-1,0,2*a*(2**r-2))
                    add(s+1,r-1,1,a)
                    add(s+1,r-1,-1,a)
            types = nxt
        assert exact_fix >= 0
        masses.append(exact_fix)
    return sum(v/2**u for u,v in enumerate(masses)), masses

previous = None
for m in (3,4,8,16,32):
    delta, masses = exact_delta(m)
    G = 2**(m*m)*prod(4**i-1 for i in range(1,m+1))
    K = G//(2**(m-1)*(2**m-1))
    assert all((v*K).denominator == 1 for v in masses)
    assert (delta*G).denominator == 1
    if m == 4:
        assert [int(v*K) for v in masses] == [82796544,82801152,13777344,514080]
    if m == 8:
        assert delta == Fraction(1124946861611093425157874724669,
                                 3477838674475140544645300224000)
    print("m =",m,"degree =",2**(m-1)*(2**m+1),
          "floor(10^18 delta) =",int(10**18*delta),
          "above 89/325 =",delta > Fraction(89,325))
    if m <= 8:
        print("derangements =",int(G*delta),"|G| =",G,"delta =",delta)
    if previous is not None:
        print("sign of change from previous tested rank =",
              int(delta > previous)-int(delta < previous))
    previous = delta
```
