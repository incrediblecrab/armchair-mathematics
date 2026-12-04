```python
from fractions import Fraction as F
from collections import defaultdict

def weight(i):
    u, e = i+1, 1
    while u % 3 == 0:
        u, e = u//3, 3*e
    return (1 if u%3 == 1 else -1), e

def check(d):
    D, L = 9*d, 81*9*d
    N = d+1
    z = F(1,2**d)
    delta = 2*z/3
    # Values in units sqrt(d): add sqrt(delta/2) times the tagged
    # D-head pair at 0 and D-1-N, to the old d-head vector at d-1.
    old = [int(i%d == d-1) for i in range(L)]
    tag = [F(9,2) * F(2)**((1-d)//2) * (1,-2,1)[i//(27*D)]
           if i%D in (0,D-1-N) and (i//D)%27 == 13 else F(0)
           for i in range(L)]
    w = [a+b for a,b in zip(old,tag)]
    nz = [i for i,b in enumerate(w) if b]
    sig, E = [1], [0]
    for i in range(L):
        s,k = weight(i)
        sig.append(sig[-1]*s)
        E.append(E[-1]+k)
    def moment(n, vec):
        # n < L: each wrapped path contains exactly one L-tail weight,
        # of conditional mean zero. Evaluate every nonwrapped path exactly.
        nums = defaultdict(F)
        for i in nz:
            t = L-1-n-i
            if t < 0: break
            if vec[i] and vec[t]:
                e = E[i+n]-E[i]-E[n]
                nums[e] += vec[i]*vec[t]*(sig[i+n]*sig[i]*sig[n])
        return F(d,L)*sum(b*F(2)**(-e) for e,b in nums.items() if b)
    shell = []
    for n in range(7*D+1):
        a,b = moment(n,old), moment(n,w)
        assert b == a + delta*int(n==N) + delta/2*int(n==D-1)
        if b: shell.append((n,b))
    assert moment(6*D,w)==0 and moment(N,w)==0
    assert moment(D-1,w)==delta/2
    print("d =",d,"shell l1/delta, l2^2/delta^2:",
          sum(abs(b/delta) for n,b in shell),
          sum((b/delta)**2 for n,b in shell))
    # Probe the longer lookahead where the active digit, not its guard, is seen.
    for q in (6,18,26,28,52,54,56):
        b = moment(q*D,w)
        print("q =",q,"moment(qD) =",b)
    b = moment(54*D,w)
    assert b > 0 and b*b == delta/(3*27**2)

for d in (3,9):
    check(d)
```
