```python
from functools import lru_cache
from math import gcd
from time import monotonic
import gc

def three(n, deadline):
    N = n*n
    full = (1 << N)-1
    row = full // ((1 << n)-1)
    keep = [row*((1 << (n-x))-1) for x in range(n)]
    neg = [(-i % n) + n*(-(i//n) % n) for i in range(N)]
    half = [i for i in range(1,N) if i < neg[i]]
    halfbits = sum(1 << i for i in half)
    order = [n//gcd(n,i%n,i//n) for i in range(N)]
    divs = [d for d in range(1,n+1) if n%d == 0]

    def shift(b,x,y):
        x %= n
        k = n*(y%n)
        if x:
            b = ((b & keep[x]) << x) | ((b & (full ^ keep[x])) >> (n-x))
        return (((b << k) & full) | (b >> (N-k))) if k else b

    @lru_cache(None)
    def segment(v,r):
        x,y = v%n,v//n
        return sum(1 << ((j*x % n)+n*(j*y % n))
                   for j in range(-r,-r+min(2*r+1,order[v])))

    def dilate(E,v,r):
        # Union of consecutive translates, by repeated doubling.
        x,y = v%n,v//n
        w = min(2*r+1,order[v])
        k = 1
        while 2*k <= w and E != full:
            E |= shift(E,k*x,k*y)
            k *= 2
        if E != full and k < w:
            E |= shift(E,(w-k)*x,(w-k)*y)
        return shift(E,-r*x,-r*y) if E != full else full

    def points(L,c,v):
        x,y,u,w = c%n,c//n,v%n,v//n
        return [((x+j*u)%n)+n*((y+j*w)%n) for j in range(-L//2+1,L//2+1)]

    def occupancy(P):
        z=0
        for i in P:
            z |= (1<<i) | (1<<neg[i])
        return z

    def sums(L,c,v):
        x,y = c%n,c//n
        D=[0,0]
        for s in range(-L,L+1):
            D[s&1] |= shift(segment(v,(L*L-s*s)//4),s*x,s*y)
        return D

    def join(E,O,P):
        for i in P:
            x,y = i%n,i//n
            E,O = (E | shift(O,x,y) | shift(O,-x,-y),
                   O | shift(E,x,y) | shift(E,-x,-y))
        return E,O

    def extend(L,E,O,U):
        # Enumerate exactly those new progressions compatible with this prefix.
        free = full ^ (E | U)
        if free.bit_count() < 2*L:
            return
        centers = free & halfbits
        if L == 1:
            while centers:
                bit = centers & -centers
                centers ^= bit
                c = bit.bit_length()-1
                yield c,0,[c],bit | (1<<neg[c])
            return
        seen = set()
        r0=L*L//4
        for v in half:
            if order[v] < L or O & segment(v,r0):
                continue
            # At s=1 the centered index interval has the same radius as at s=0.
            C = centers & ~dilate(E,v,r0)
            while C:
                bit=C & -C
                C ^= bit
                c=bit.bit_length()-1
                P=points(L,c,v)
                V=occupancy(P)
                if V in seen or V & U or V.bit_count()!=2*L:
                    continue
                seen.add(V)
                x,y = c%n,c//n
                if all(not ((E if s&1 else O) &
                            shift(segment(v,(L*L-s*s)//4),s*x,s*y))
                       for s in range(2,L+1)):
                    yield c,v,P,V

    def verify(P):
        A=P+[neg[i] for i in P[1:]]
        assert len(set(A)) == 2*n-1
        # Independent cardinality-aware recurrence on the actual punctured set.
        D=[0]*(n+1)
        D[0]=1
        for j,i in enumerate(A,1):
            for k in range(min(j,n),0,-1):
                D[k] |= shift(D[k-1],i%n,i//n)
        assert not D[n]&1
        print("COUNTEREXAMPLE n =",n,"A =",[(i%n,i//n) for i in A],
              "|Sigma_n(A)| =",D[n].bit_count(),"zero absent",flush=True)

    stats=[0,0,0]
    for a in range(1,n,2):
        for b in range(1,a+1,2):
            h=n-a-b
            if not 1<=h<=b:
                continue
            stats[0]+=1
            firsts=set()
            for d in divs:
                if n//d < a:
                    continue
                for g in divs:
                    for x in range(g):
                        c=x+n*(g%n)
                        P=points(a,c,d)
                        U=occupancy(P)
                        if U.bit_count()!=2*a or U in firsts:
                            continue
                        firsts.add(U)
                        E,O=sums(a,c,d)
                        if O&1:
                            continue
                        stats[1]+=1
                        for z,v,Q,V in extend(b,E,O,U):
                            stats[2]+=1
                            F,T=join(E,O,Q)
                            assert not T&1
                            for _,_,R,_ in extend(h,F,T,U|V):
                                verify(P+Q+R)
                                return True
                            if stats[2]%256==0 and monotonic()>deadline:
                                print("incomplete",n,"at lengths",a,b,h,"counts",stats,flush=True)
                                return None
                        if monotonic()>deadline:
                            print("incomplete",n,"at lengths",a,b,h,"counts",stats,flush=True)
                            return None
    print("exhausted",n,"length partitions / normalized firsts / compatible prefixes",
          *stats,"counterexamples 0",flush=True)
    return False

start=monotonic()
for n in (9,15,21,25,27,33,35,39,45,17,19,23,29,31,37,41,43,47,49,51,55,57,63,65,69,75,77,81):
    ans=three(n,start+235)
    if ans is not False:
        break
    gc.collect()
print("seconds",round(monotonic()-start,2))
```
