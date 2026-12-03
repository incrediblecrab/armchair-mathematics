```python
from collections import Counter

# For a fixed potential fold u -> v, row[h] records every k for which
# some allowed z has distances (d(u,z), d(v,z)) = (h,k).
# N[u] <= N[v] iff the closed-distance set E={0} union D is forward-closed.
def closure(mask, rows):
    todo = mask
    while todo:
        bit = todo & -todo
        todo ^= bit
        new = rows[bit.bit_length()-1] & ~mask
        mask |= new
        todo |= new
    return mask

def distance_pairs(n, i, j, t):
    delta = i+j-2*t
    for r in range(n-delta+1):         # flips among coordinates where u=v
        for s in range(delta+1):       # flips among coordinates where u!=v
            h, k = r+s, r+delta-s
            lo = i+h-2*(min(r,t)+min(s,i-t))
            hi = i+h-2*(max(0,r-(n-i-j+t))+max(0,s-(j-t)))
            yield h,k,lo,hi            # attainable z weights: lo,lo+2,...,hi

def audit(B):
    counts = [Counter() for _ in range(B+1)]
    examples = []
    for n in range(1,3*B+1):
        m = min(B,n)
        intervals = [(a,b) for b in range(1,m+1) if n<=3*b
                      for a in range(min(b-1,n-b)+1)]
        for a,b in intervals:
            counts[b]['intervals'] += 1
        for i in range(m+1):
            for j in range(m+1):
                if i == j:
                    continue
                ab = [(a,b) for a,b in intervals if a<=min(i,j) and max(i,j)<=b]
                if not ab:
                    continue
                for t in range(max(0,i+j-n),min(i,j)+1):
                    pairs = list(distance_pairs(n,i,j,t))
                    for a,b in ab:
                        stats = counts[b]
                        stats['pair_orbits'] += 1
                        M = min(n,2*b)
                        rows = [0]*(M+1)
                        for h,k,lo,hi in pairs:
                            # a<b, so intersecting the weight range suffices
                            # even though its attainable weights have fixed parity.
                            if lo<=b and hi>=a:
                                rows[h] |= 1<<k
                        base = closure(3,rows)
                        radius = a+b  # a+b<=n: weight-a vertices minimize max distance
                        required = (1<<(radius+1))-1
                        if base & required == required:
                            stats['inclusion_forces_universal'] += 1
                            continue
                        # Strictness needs some k in E and h outside E with h->k.
                        # If possible without a universal vertex, the least closed
                        # extension of {0,1,k} is itself such a witness.
                        for k in range(M+1):
                            least = closure(base | (1<<k),rows)
                            if least & required == required:
                                continue
                            bad_h = next((h for h,R in enumerate(rows)
                                          if (R>>k)&1 and not (least>>h)&1), None)
                            if bad_h is not None:
                                stats['nonuniversal_strict_possible'] += 1
                                if len(examples)<20:
                                    D = tuple(d for d in range(1,M+1) if least>>d&1)
                                    examples.append((n,a,b,D,i,j,t,bad_h,k))
                                break
                        else:
                            stats['nonuniversal_inclusion_only_equal'] += 1
    total=Counter()
    for b in range(1,B+1):
        total.update(counts[b])
        print('b',b,dict(counts[b]),flush=True)
    print('total',dict(total),'exceptions',examples,flush=True)

# Validate the Venn formula against every actual z, independently of any fold.
for n in range(1,8):
    for i in range(n+1):
        u=(1<<i)-1
        for j in range(n+1):
            for t in range(max(0,i+j-n),min(i,j)+1):
                v=((1<<t)-1) | (((1<<(j-t))-1)<<i)
                predicted={(h,k,w) for h,k,l,H in distance_pairs(n,i,j,t)
                           for w in range(l,H+1,2)}
                actual={((u^z).bit_count(),(v^z).bit_count(),z.bit_count())
                        for z in range(1<<n)}
                assert actual==predicted
print("Venn formula checked through n=7",flush=True)
audit(12)
```
