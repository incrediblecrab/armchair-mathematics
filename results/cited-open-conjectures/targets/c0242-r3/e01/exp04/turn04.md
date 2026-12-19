```python
from math import comb
from time import monotonic
import numpy as np
from sympy import primerange, prevprime

# Search the same triples for all remaining periods at a given t.
# A prefix of length M contains at most six 1s of each weight parity.
# Once its length reaches M, it determines E and O uniquely.
MIN_M = 330
end = monotonic() + 245

def subset_sums(weights, p):
    size = 1 << len(weights)
    x = np.empty(size, dtype=np.int64)
    y = np.empty_like(x)
    x[0] = y[0] = 0
    k = 1
    for a,b in weights:
        x[k:2*k] = (x[:k]+a) % p
        y[k:2*k] = (y[:k]+b) % p
        k *= 2
    return x,y

def positions(mask, start):
    while mask:
        bit = mask & -mask
        yield start + bit.bit_length()-1
        mask ^= bit

def exact_differences(n,m,A,d):
    row = [0]*m
    w = 1
    for i in range(d+1):
        row[i%m] += w
        w = w*(d-i)//(i+1)
    return tuple(sum((-1 if (d-a+s)&1 else 1)*row[(a-s)%m] for a in A)
                 for s in range(min(n-d+1,4)))

def scan(t):
    n,h = 30*t+4,15*t+2
    words = [()]
    length = tested = candidates = 0
    maxwords = 1
    low_p = int(prevprime(h+1))
    for p0 in reversed(list(primerange(low_p,n-2))):
        p = int(p0)
        d = n-p
        u = d-3
        gap = d+1-length
        if monotonic()>end or gap>39:
            return ("partial",length,tested,candidates,maxwords,"gap",gap)
        # Mod p, (1-z)^(n-3)=(1-z^p)(1-z)^u. By reflection F(k+p)=F(d-k).
        # Thus the two required signed differences are dot products on [0,d]
        # with antisymmetric weight vectors w0,w1. For a_i=(-1)^i*C(u,i),
        # their entries are a_k-a_(k-3) and a_(k-1)-a_(k-2), respectively.
        needed = set(range(length,d+1))
        for word in words:
            needed.update(word)
        top = max(min(k,d-k) for k in needed)
        a = [0,0,0,1]
        for i in range(1,top+1):
            a.append(a[-1]*(i-1-u)*pow(i,-1,p) % p)
        weight = {}
        for k in needed:
            j = min(k,d-k)
            s = 1 if k==j else -1
            weight[k] = (s*(a[j+3]-a[j]) % p, s*(a[j+2]-a[j+1]) % p)
        mid = length+gap//2
        lx,ly = subset_sums([weight[k] for k in range(length,mid)],p)
        rx,ry = subset_sums([weight[k] for k in range(mid,d+1)],p)
        keys = lx*p+ly
        perm = np.argsort(keys)
        sortedkeys = keys[perm]
        nextwords = []
        first_m = max(MIN_M,length+1)
        periods = range(first_m+(first_m&1),min(d+1,h)+1,2)
        for wi,word in enumerate(words):
            if wi%64==0 and monotonic()>end:
                return ("partial",length,tested,candidates,maxwords,"time")
            tx = -sum(weight[k][0] for k in word)
            ty = -sum(weight[k][1] for k in word)
            target = ((tx-rx)%p)*p + ((ty-ry)%p)
            where = sortedkeys.searchsorted(target)
            hit = np.flatnonzero(sortedkeys[np.minimum(where,len(keys)-1)]==target)
            for ri0 in hit:
                ri = int(ri0)
                for idx in range(int(where[ri]),int(sortedkeys.searchsorted(target[ri],"right"))):
                    w = word + tuple(positions(int(perm[idx]),length)) + tuple(positions(ri,mid))
                    if len(w)>=12 and periods:
                        for m in periods:
                            B = {k for k in w if k<m}
                            if len(B)!=12 or any((k%m in B)!=(k in w) for k in range(m,d+1)):
                                continue
                            R = {min((k-h)%m,(h-k)%m) for k in B}
                            E = tuple(sorted(r for r in R if r%2==0))
                            O = tuple(sorted(r for r in R if r%2==1))
                            if 0 in R or m//2 in R or len(E)!=3 or len(O)!=3:
                                continue
                            candidates += 1
                            D = exact_differences(n,m,B,n-3)
                            if D==(0,0,0,0):
                                deg = n-4
                                while not exact_differences(n,m,B,deg)[0]:
                                    deg -= 1
                                print("EXACT",dict(t=t,n=n,M=m,E=E,O=O,
                                      differences=D,degree=deg,deficit=n-deg),flush=True)
                                return ("found",)
                    # Only longer periods remain live after this stage.
                    if len(w)<=12:
                        odd = sum(k&1 for k in w)
                        if odd<=6 and len(w)-odd<=6:
                            nextwords.append(w)
            if len(nextwords)>100000:
                return ("partial",length,tested,candidates,maxwords,"prefix cap")
        tested += len(periods)
        words,length = nextwords,d+1
        maxwords = max(maxwords,len(words))
        if length>=h:
            assert tested == (h-MIN_M)//2+1
            return ("complete",h,tested,candidates,maxwords)
    raise AssertionError("last prime did not cover h")

done = []
total = 0
for t in range(273,529):
    if monotonic()>end:
        break
    r = scan(t)
    print("t",t,r,flush=True)
    if r[0]=="found":
        break
    if r[0]=="complete":
        done.append(t)
        total += sum(comb((m//2-1)//2,3)*comb((m//2)//2,3)
                     for m in range(MIN_M,15*t+3,2))
print("complete t",done,"six-radius choices for complete t, M>=330",total,flush=True)
```
