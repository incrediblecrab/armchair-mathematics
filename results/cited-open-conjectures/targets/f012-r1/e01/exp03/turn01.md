```python
from math import comb, factorial, prod
from collections import Counter
import numpy as np

def parts(n, least=1):
    if n == 0:
        yield ()
    for j in range(least, n+1):
        for rest in parts(n-j, j):
            yield (j,) + rest

def class_size(p):
    return factorial(sum(p)) // prod(j**a * factorial(a) for j,a in Counter(p).items())

R = 8
partitions = [p for r in range(1,R+1) for p in parts(r)]
weights = {p: class_size(p) for p in partitions}
def arr(x):
    return np.array(x, dtype=object)
def shifted_count(k,b,a):
    return comb(k-a+b,b) if k >= a else 0
def cyclic_mul(x,y):
    return [sum(x[i]*y[(j-i)%5] for i in range(5)) for j in range(5)]

stats = Counter()
hits = []
for b in (0,1,2,3,4,5,7,9,11,15):
    modes = ['ordinary']
    if b%2:
        modes.append('nonzero_shared_coset')
    if b==4:
        modes.append('mod5')
    dmax = (b+2)*R
    pre = {(r,f): np.zeros((2,(b+2)*r+2),dtype=object)
           for r in range(1,R+1) for f in modes}
    signs = arr([(-1)**i*comb(b,i) for i in range(b+1)])
    for k in range(dmax+2):
        u = k*(k+1)//2
        K = np.convolve(signs, arr([1+u,-2*u,1+u]))
        D = {}
        for j in range(1,R+1):
            v = np.zeros(j*(b+2)+1,dtype=object)
            v[::j] = K
            D[j] = v
        counts = [shifted_count(k,b,a) for a in range(5)] if b==4 else []
        if counts:
            by_cycle = {}
            for j in range(1,R+1):
                y = [0]*5
                for a,c in enumerate(counts):
                    y[j*a%5] += c
                by_cycle[j] = y
        kp = {():arr([1])}
        zp = {():[1,0,0,0,0]}
        for p in partitions:
            r = sum(p)
            d = (b+2)*r
            j, rest = p[0], p[1:]
            # Keep full products: a larger partition can need coefficients
            # even if k has passed the smaller partition's cutoff.
            kp[p] = np.convolve(D[j],kp[rest])
            if counts:
                zp[p] = cyclic_mul(zp[rest],by_cycle[j])
            if k>d+1:
                continue
            scalars = {'ordinary':comb(k+b,b)**len(p)}
            if b%2:
                scalars['nonzero_shared_coset'] = shifted_count(k,b,(b+1)//2)**len(p)
            if counts:
                scalars['mod5'] = zp[p][0]
            N = min(d+2-k,len(kp[p]))
            for f,c in scalars.items():
                if c:
                    pre[r,f][1,k:k+N] += kp[p][:N]*(weights[p]*c)
                if len(p)==r:
                    pre[r,f][0,k] = (1+6*u)**r*c

    for r in range(1,R+1):
        d = (b+2)*r
        det = [(-1)**i*comb(d+1,i) for i in range(d+2)]
        result = {}
        for f in modes:
            e,v = pre[r,f]
            identity = list(np.convolve(e,arr(det))[:d+2])
            numer = [v[i]-(v[i-1] if i else 0) for i in range(d+2)]
            assert all(x%factorial(r)==0 for x in numer)
            inv = [x//factorial(r) for x in numer]
            assert identity[-1]==inv[-1]==0
            index = 5**(r-1) if f=='mod5' else 1
            assert sum(identity)*factorial(b)**r == factorial(d)*3**r*index
            result[f] = (identity,inv)
        if b%2:
            result['shared_q2'] = tuple([x+y for x,y in zip(a,c)] for a,c in
                zip(result['ordinary'], result['nonzero_shared_coset']))
        for f,(identity,inv) in result.items():
            assert all(0<=v<=h for h,v in zip(identity,inv)), (b,r,f)
            active = [m for m,h in enumerate(identity) if h]
            stats[f,'polys'] += 1
            stats[f,'degrees'] += len(active)
            for m in active:
                if inv[m]==0:
                    hits.append((b,r,f,m,identity[m]))
            if f in ('shared_q2','mod5'):
                new = [m for m in active if not result['ordinary'][0][m] and m!=max(active)]
                stats[f,'new_nonleading'] += len(new)
                if (b,r) in ((3,2),(5,3),(7,4),(4,4),(4,5)):
                    print('b,r,mode',b,r,f,'new nonleading (m,identity,invariants)',
                          [(m,identity[m],inv[m]) for m in new], flush=True)
print('totals',dict(stats))
print('zero-invariant hits (single shared coset listed separately)',hits[:40], 'count',len(hits))
```
