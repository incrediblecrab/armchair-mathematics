```python
import base64, hashlib, zlib
from collections import Counter
from math import gcd
import numpy as np

# Three independent raw triple-sum equations imply, by the adjugate,
# that m*abs(det) annihilates all three circle parameters. From turn 1
# the maximum orders are respectively 81,81,81,54,81. Sweep a superset
# of the rank-three strata instead of constructing their intersections.
names = ("4+1+1", "3+2+1", "2+2+2", "two 2-cycles", "3-cycle")
powers = np.array([1 << i for i in range(6)], dtype=np.uint8)
pop = np.array([i.bit_count() for i in range(64)], dtype=np.uint8)
subs = np.arange(64)
least = np.array([(int(i) & -int(i)).bit_length()-1 if i else 0 for i in subs])

def eligible(n, delta, d):
    r = len(d)
    row = np.arange(r)
    inside = np.zeros((r,n), dtype=bool)
    inside[row[:,None],d] = True
    anchor = inside[row[:,None],(d+delta)%n]
    assert np.all(anchor.sum(axis=1)>=3)

    # T[a,I] has bit b iff d_j-d_a+d_b belongs to D for every j in I.
    diff = d[:,None,:,None]-d[:,:,None,None]+d[:,None,None,:]
    single = (inside[row[:,None,None,None],diff%n]*powers).sum(axis=3,dtype=np.uint8)
    T = np.full((r,6,1),63,dtype=np.uint8)
    for j in range(6):
        T = np.concatenate((T,T & single[:,:,j,None]),axis=2)
    stabilizer = pop[T[:,0,63]]
    witnesses = pop[T[:,least,subs]]
    # Count distinct translated SETS, not just shift indices. A selected
    # hole with only one or two distinct witnesses implies size <=64.
    ok = witnesses >= 3*stabilizer[:,None]
    ok[:,0] = True  # harmless upper bound even for a periodic D
    prev = np.zeros(r,dtype=np.uint8)
    count = np.zeros(r,dtype=np.int16)
    for a in range(6):
        new = (T[:,a,:] & prev[:,None]) == 0
        count += anchor[:,a]*np.count_nonzero(ok & new,axis=1)
        prev |= anchor[:,a]*powers[a]
    return count

def direct(n,delta,D):
    blocks = set(frozenset((x+t)%n for x in D) for t in range(n))
    ab = [b for b in blocks if 0 in b and delta in b]
    holes = set()
    for b in ab:
        L = list(b)
        for mask in range(64):
            h = frozenset(x for j,x in enumerate(L) if mask>>j&1)
            if not h or sum(h<=z for z in blocks)>=3:
                holes.add(h)
    return len(holes)

def canonical(n,delta,D,units):
    # Multiplication by a unit; translating D does not change its blocks.
    # Reversing delta translates the unordered anchor pair.
    return min((min(u*delta%n,(-u*delta)%n),) +
               min(tuple(sorted((u*(x-a))%n for x in D)) for a in D)
               for u in units)

counts = [Counter() for _ in names]
hard = set()
units = {n:[u for u in range(1,n) if gcd(n,u)==1] for n in range(6,82)}
checked = 0
for n in range(6,82):
    div = [k for k in range(1,n) if n%k==0]
    p,q = np.indices((n,n),dtype=np.int16).reshape(2,-1)
    for typ in range(5):
        if typ==3 and (n%2 or n>54): continue
        if typ==4 and n%3: continue
        for g in div:
            # For paths normalize delta to gcd(n,delta). For full cycles
            # normalize one other base to g instead. Every unit preserves
            # the full 2- or 3-cycle; the unordered edge is unchanged up to
            # translation on replacing delta by -delta in the 3-cycle.
            if typ==0:
                delta, cols = g,(0,g,2*g,3*g,p,q)
            elif typ==1:
                delta, cols = g,(0,g,2*g,p,p+g,q)
            elif typ==2:
                delta, cols = g,(0,g,p,p+g,q,q+g)
            elif typ==3:
                delta = n//2
                cols = (0,delta,g,g+delta,p,q)
            else:
                delta = n//3
                cols = (0,delta,2*delta,g,p,q)
            d = np.column_stack(np.broadcast_arrays(*cols)).astype(np.int16)%n
            if typ!=1:
                d = d[p<q]
            d.sort(axis=1)
            d = d[(np.diff(d,axis=1)>0).all(axis=1)]
            if not len(d): continue
            d = d[np.gcd(np.gcd.reduce(d,axis=1),n)==1]
            if not len(d): continue
            c = counts[typ]
            for start in range(0,len(d),1024):
                z = d[start:start+1024]
                k = eligible(n,delta,z)
                c["parameter rows"] += len(z)
                c["peak"] = max(c["peak"],int(k.max()))
                c["over64 rows"] += int(np.count_nonzero(k>64))
                if start==0 and (n+typ+g)%37==0:
                    i = len(z)//2
                    assert direct(n,delta,tuple(map(int,z[i])))==k[i]
                    checked += 1
                for i in np.flatnonzero(k>64):
                    D = tuple(map(int,z[i]))
                    rep = (n,)+canonical(n,delta,D,units[n])
                    if rep not in hard:
                        assert direct(rep[0],rep[1],rep[2:])==k[i]
                        hard.add(rep)
    if n%10==0:
        print("through",n,"distinct hard anchored classes",len(hard),flush=True)

for name,c in zip(names,counts):
    print(name,dict(c))
print("additional direct checks",checked,"hard classes by order",
      sorted(Counter(x[0] for x in hard).items()))
blob = bytes(v for x in sorted(hard) for v in x)
print("remaining records (n,delta, sorted D), sha256",hashlib.sha256(blob).hexdigest())
packed = base64.b85encode(zlib.compress(blob,9)).decode()
if len(packed)<=12000:
    print("b85",repr(packed))
else:
    print("compressed chars",len(packed),"first and last",min(hard),max(hard))
```
