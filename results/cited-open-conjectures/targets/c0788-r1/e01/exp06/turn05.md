```python
from functools import lru_cache
from math import gcd
from signal import SIGALRM, signal, alarm
from time import monotonic
import gc

def three(n):
    N = n*n
    W = (1 << n)-1
    G = (1 << N)-1
    rep = G//W
    keep = [rep*((1 << (n-x))-1) for x in range(n)]
    half = n//2
    low = (1 << (half+1))-1
    div = [d for d in range(1,n+1) if n%d == 0]
    neg = [(-i % n)+n*(-(i//n) % n) for i in range(N)]
    canon = sum(1 << i for i in range(1,N) if i < neg[i])

    def bits(A):
        while A:
            b = A & -A
            yield b.bit_length()-1
            A ^= b

    def rot(A,k):
        k %= n
        return (((A << k) & W) | (A >> (n-k))) if k else A

    @lru_cache(16000)
    def dil(A,v,r):
        if not A or A == W or not v or not r:
            return A
        w = min(2*r+1,n//gcd(v,n))
        k = 1
        while 2*k <= w and A != W:
            A |= rot(A,k*v)
            k *= 2
        if k < w and A != W:
            A |= rot(A,(w-k)*v)
        return rot(A,-r*v) if A != W else W

    @lru_cache(16000)
    def pull(s,D):
        if D == W or not D or s == 1:
            return D
        if s == 0:
            return W if D&1 else 0
        return sum(1 << x for x in range(n) if (D >> (s*x % n))&1)

    def sh(A,x,y):
        x %= n
        k = n*(y%n)
        if x:
            A = ((A & keep[x]) << x) | ((A & (G ^ keep[x])) >> (n-x))
        return (((A << k) & G) | (A >> (N-k))) if k else A

    @lru_cache(6000)
    def seg(u,v,r):
        o = n//gcd(n,u,v)
        return sum(1 << ((j*u % n)+n*(j*v % n))
                   for j in range(-r,-r+min(2*r+1,o)))

    def pts(L,x,y,u,v):
        return [((x+j*u)%n)+n*((y+j*v)%n) for j in range(-(L//2),L//2+1)]

    def occ(P):
        V = 0
        for i in P:
            V |= (1<<i) | (1<<neg[i])
        return V

    def join(E,O,P):
        for i in P:
            x,y = i%n,i//n
            E,O = (E | sh(O,x,y) | sh(O,-x,-y),
                   O | sh(E,x,y) | sh(E,-x,-y))
        return E,O

    @lru_cache(None)
    def constraints(L):
        return [(s,(L*L-s*s)//4) for s in dict.fromkeys((0,1,L,*range(2,L)))]

    @lru_cache(5000)
    def height_options(L,ef,of):
        out = []
        for v in range(half+1):
            C = low
            for s,r in constraints(L):
                C &= ~pull(s,dil(ef if s&1 else of,v,r))
                if not C:
                    break
            if C:
                out.append((v,C))
        return out

    def extend(L,E,O,U,exclude):
        # If all n pairs lie on rows +/-y, those pairs exhaust both rows.
        # Either intact row is itself an n-point zero sum.
        free = G ^ (E|U)
        if free.bit_count() < 2*L:
            return
        if L == 1:
            C = free & canon
            if exclude is not None:
                C &= ~((W << (n*exclude)) | (W << (n*(-exclude%n))))
            for i in bits(C):
                yield [i],(1<<i)|(1<<neg[i]),0,i//n
            return
        er = [(E >> (y*n)) & W for y in range(n)]
        od = [(O >> (y*n)) & W for y in range(n)]
        ur = [(U >> (y*n)) & W for y in range(n)]
        ef = sum(1<<y for y in range(n) if er[y]==W)
        of = sum(1<<y for y in range(n) if od[y]==W)
        seen = set()
        for v,CY in height_options(L,ef,of):
            if not v and exclude is not None:
                CY &= ~(1<<exclude)
            for y in bits(CY):
                cs = (W if y else low ^ 1) & ~er[y] & ~ur[y]
                if not cs:
                    continue
                if not v:
                    cond = [(s,r,(er if s&1 else od)[s*y%n])
                            for s,r in constraints(L)]
                    cond = [(s,r,m) for s,r,m in cond if m]
                    for u in range(1,half+1):
                        if n//gcd(n,u) < L:
                            continue
                        C = cs & ~dil(ur[y],u,L//2)
                        for s,r,m in cond:
                            if not C:
                                break
                            C &= ~pull(s,dil(m,u,r))
                        for x in bits(C):
                            P = pts(L,x,y,u,0)
                            V = occ(P)
                            if V.bit_count()==2*L and V not in seen:
                                assert not V&U
                                seen.add(V)
                                yield P,V,0,y
                else:
                    for u in range(n):
                        if n//gcd(n,u,v) < L or O & seg(u,v,L*L//4):
                            continue
                        for x in bits(cs):
                            P = pts(L,x,y,u,v)
                            V = occ(P)
                            if V in seen or V&U or V.bit_count()!=2*L:
                                continue
                            seen.add(V)
                            if all(not ((E if s&1 else O) &
                                        sh(seg(u,v,r),s*x,s*y))
                                   for s,r in constraints(L) if s):
                                yield P,V,v,y

    def direct(P):
        A = P+[neg[i] for i in P[1:]]
        assert len(set(A)) == 2*n-1
        D = [0]*(n+1)
        D[0] = 1
        for j,i in enumerate(A,1):
            for k in range(min(n,j),0,-1):
                D[k] |= sh(D[k-1],i%n,i//n)
        assert not D[n]&1
        print("COUNTEREXAMPLE",n,[(i%n,i//n) for i in A],
              "size of Sigma_n",D[n].bit_count(),"origin absent",flush=True)

    stats = [0,0]
    for a in range(1,n,2):
        lengths = [(b,n-a-b) for b in range(1,a+1,2) if 1<=n-a-b<=b]
        if not lengths:
            continue
        stats[0] += len(lengths)
        seen = set()
        for d in div:
            if n//d < a:
                continue
            for g in div:
                y = g%n
                for x in range(g):
                    if any(s*y%n==0 and ((dil(1,d,(a*a-s*s)//4) >> (s*x%n))&1)
                           for s in range(n//g,a+1,2*(n//g))):
                        continue
                    P = pts(a,x,y,d,0)
                    U = occ(P)
                    if U in seen or U.bit_count()!=2*a:
                        continue
                    seen.add(U)
                    E,O = join(1,0,P)
                    assert not O&1
                    for b,h in lengths:
                        for Q,V,v,z in extend(b,E,O,U,None):
                            stats[1] += 1
                            F,T = join(E,O,Q)
                            assert not T&1
                            exc = min(y,-y%n) if not v and z in (y,-y%n) else None
                            for R,_,_,_ in extend(h,F,T,U|V,exc):
                                direct(P+Q+R)
                                return True
    print("exhausted",n,"partitions",stats[0],"compatible prefixes",stats[1],
          "counterexamples 0",flush=True)
    return False

class Timeout(Exception):
    pass
def stop(*unused):
    raise Timeout
signal(SIGALRM,stop)
start = monotonic()
alarm(242)
try:
    for n in (9,15,45,53,59,61,67,69,71,73,75,77,79,81,83,85,87,89,91,93,95,97,99,101,105,117,125,135,147,165):
        if three(n):
            break
        gc.collect()
except Timeout:
    print("incomplete at",n,flush=True)
finally:
    alarm(0)
print("seconds",round(monotonic()-start,2))
```
