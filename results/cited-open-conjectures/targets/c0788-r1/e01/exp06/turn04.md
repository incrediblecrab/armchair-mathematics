```python
from functools import lru_cache
from itertools import combinations
from math import comb, gcd
from signal import SIGALRM, alarm, signal
from time import monotonic

def four(m):
    n = 3*m
    B = (m+1)//2
    # Encode (a mod 3, y mod n, parity) as a+3*z, where
    # z = y mod n and z = parity mod 2. The odd origin is z=n.
    size = 6*n
    full = (1 << size)-1
    row = full//7
    keep = [row*((1 << (3-a))-1) for a in range(3)]
    def shift(D,a,z):
        a %= 3
        k = 3*(z % (2*n))
        if a:
            D = ((D & keep[a]) << a) | ((D & (full ^ keep[a])) >> (3-a))
        return (((D << k) & full) | (D >> (size-k))) if k else D
    def toggle(D):
        return ((D << (3*n)) & full) | (D >> (3*n))

    Q = [(a,y) for y in range(n) for a in range(3)
         if a+3*y < (-a % 3)+3*(-y % n)]
    V = [(a, y if y&1 else y+n) for a,y in Q]
    N = len(Q)
    def grow(D,j,r):
        a,z = V[j]
        w = 2*r+1
        k = 1
        while 2*k <= w:
            D |= shift(D,k*a,k*z)
            k *= 2
        if w != k:
            D |= shift(D,(w-k)*a,(w-k)*z)
        return shift(D,-r*a,-r*z)
    @lru_cache(None)
    def single(j,r):
        return grow(1,j,r)
    @lru_cache(12000)
    def pair(i,j,r):
        return grow(single(i,r),j,r)
    @lru_cache(12000)
    def opposite_pair(i,j,r):
        return toggle(pair(i,j,r))

    # Test sharpness: do any quadruples fail at B-1, and if so, why?
    # A surjective height map with absolute heights (1,1,1,3)
    # obstructs r=B-1: an odd height sum is nonzero and has magnitude < n.
    strip = set()
    for h in (0,m,2*m):
        for b in range(n):
            if gcd(h,b,n) != 1:
                continue
            one,three = [],[]
            for i,(a,y) in enumerate(Q):
                w = (h*a+b*y)%n
                if w == 1 or w == n-1:
                    one.append(i)
                elif w == 3 or w == n-3:
                    three.append(i)
            assert len(one)==len(three)==3
            strip.update(tuple(sorted(one+[i])) for i in three)

    r = B-1
    S = [single(i,r) for i in range(N)]
    T = [toggle(x) for x in S]
    nbr = [sum(1<<j for j in range(i+1,N) if not S[i]&T[j]) for i in range(N)]
    def bits(x):
        while x:
            b=x&-x
            yield b.bit_length()-1
            x^=b

    misses = matched_strip = at_B = 0
    exceptional = None
    worst = None
    for i in range(N):
        for j in bits(nbr[i]):
            tail = nbr[i] & nbr[j]
            if not tail:
                continue
            M = pair(i,j,r)
            for k in bits(tail):
                if M & T[k]:
                    continue
                for l in bits(tail & nbr[k]):
                    if M & opposite_pair(k,l,r):
                        continue
                    I = (i,j,k,l)
                    misses += 1
                    if I in strip:
                        matched_strip += 1
                    elif exceptional is None:
                        exceptional = tuple(Q[v] for v in I)
                    if not pair(i,j,B) & opposite_pair(k,l,B):
                        at_B += 1
                        if worst is None:
                            worst = tuple(Q[v] for v in I)
    assert matched_strip == len(strip)
    if m == 3:
        # Independent literal bounded integer-count search at both radii.
        from itertools import product
        def brute(I,t):
            for s in product(range(-t,t+1),repeat=4):
                if (sum(s)&1 and sum(u*Q[v][0] for u,v in zip(s,I))%3==0
                        and sum(u*Q[v][1] for u,v in zip(s,I))%n==0):
                    return True
            return False
        for t,expected in ((r,misses),(B,at_B)):
            assert sum(not brute(I,t) for I in combinations(range(N),4))==expected
    print("n",n,"quartets",comb(N,4),"fail at B-1",misses,
          "explained by (1,1,1,3) heights",matched_strip,
          "other",misses-matched_strip,"fail at B",at_B,
          *(("first other",exceptional) if exceptional else ()),
          *(("unresolved quotient",worst) if worst else ()),flush=True)
    return at_B

class Budget(Exception):
    pass
def stop(*args):
    raise Budget
signal(SIGALRM,stop)
alarm(240)
start=monotonic()
try:
    for m in list(range(3,102,2))+[105,125,155,201,243,315,405]:
        if four(m):
            break
except Budget:
    print("incomplete at m",m,flush=True)
finally:
    alarm(0)
print("seconds",round(monotonic()-start,2))
```
