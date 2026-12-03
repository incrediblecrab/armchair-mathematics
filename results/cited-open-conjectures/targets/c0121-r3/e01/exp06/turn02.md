```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb

@cache
def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def kernel(r, s, t, h, k):
    d = k+t-h
    f = [C(r,l)*C(r+t-l,h-l)*C(s+l,k) for l in range(min(r,h)+1)]
    while f and not f[-1]:
        f.pop()
    if not f:
        return []
    if d >= 0:
        p = [0]*(len(f)+d)
        for l,w in enumerate(f):
            if w:
                for u in range(d+1):
                    p[l+u] += w*C(d,u)
        return p
    for _ in range(-d):
        assert len(f) >= 2
        q = [f[0]]
        for x in f[1:-1]:
            q.append(x-q[-1])
        assert f[-1] == q[-1]
        f = q
    return f

def block(r, s, t, h, k):
    d = k+t-h
    out = Counter()
    for l,w in enumerate(kernel(r,s,t,h,k)):
        if not w:
            continue
        assert w > 0
        for u in range(h+1):
            v0 = w*C(h,u)
            for v in range(k+1):
                out[l+u-r-t,d-l+v-s] += v0*C(k,v)
    return out

# Independent coefficient-free Ptolemy recursion in the original five variables.
seed = [(0,3),(3,6),(0,6),(0,2),(3,5)]
zero = (0,)*5
one = Counter({zero:1})
def mul(f,g):
    out = Counter()
    for a,v in f.items():
        for b,w in g.items():
            out[tuple(i+j for i,j in zip(a,b))] += v*w
    return out

@cache
def diag(i,j):
    if i > j:
        return diag(j,i)
    if j-i in (1,7):
        return one
    if (i,j) in seed:
        return Counter({tuple(int(e==(i,j)) for e in seed):1})
    for z,(a,b) in enumerate(seed):
        if i<a<j<b or a<i<b<j:
            f = mul(diag(i,a),diag(j,b)) + mul(diag(i,b),diag(j,a))
            return Counter({e[:z]+(e[z]-1,)+e[z+1:]:v for e,v in f.items()})
    raise AssertionError((i,j))

for r,s,t in [(1,1,1),(4,2,1),(1,3,4),(3,4,2)]:
    direct = one
    for e,n in zip([(1,4),(4,7),(1,7)],(r,s,t)):
        for _ in range(n):
            direct = mul(direct,diag(*e))
    folded = Counter()
    for h,k in product(range(r+t+1),range(r+s+1)):
        for (a,b),v in block(r,s,t,h,k).items():
            folded[a,b,h-k-t,-h,-k] = v
    assert direct == folded
    print("Ptolemy full-expansion match:", (r,s,t), len(direct), "Laurent terms")

powers = [(10**6,1,2),(1,10**6,128),(2,1,512),(257,131,3),
          (3,131,257),(131,257,3),(10**5,10**6,4)]
extra = {(257,131,3):[(190,6),(256,4),(3,130)],
         (2,1,512):[(256,2),(510,3),(514,3)],
         (3,131,257):[(255,4),(8,130)]}
stats = Counter()
for r,s,t in powers:
    params = set(product(range(min(6,r+t)+1),range(min(6,r+s)+1)))
    params.update(extra.get((r,s,t),[]))
    for h,k in sorted(params):
        tab = block(r,s,t,h,k)
        stats["requested_blocks"] += 1
        if not tab:
            continue
        stats["nonempty_blocks"] += 1
        for axis in (0,1):
            lines = defaultdict(dict)
            for ab,v in tab.items():
                lines[ab[1-axis]][ab[axis]] = v
            for fixed,line in lines.items():
                lo,hi = min(line),max(line)
                seq = [line.get(q,0) for q in range(lo,hi+1)]
                for q,(x,y,z) in enumerate(zip(seq,seq[1:],seq[2:]),lo+1):
                    if y*y < x*z:
                        print("LC FAILURE: (r,s,t,h,k,axis,fixed,q); triple",
                              (r,s,t,h,k,"AB"[axis],fixed,q),(x,y,z))
                        raise SystemExit
                mode = seq.index(max(seq))
                if min(seq)<=0 or any(x>y for x,y in zip(seq[:mode],seq[1:mode+1])) or any(x<y for x,y in zip(seq[mode:],seq[mode+1:])):
                    print("GAP OR UNIMODALITY FAILURE:", (r,s,t,h,k,"AB"[axis],fixed,lo),seq)
                    raise SystemExit
                stats["nonzero_AB_slices"] += 1
                stats["interior_triples"] += max(0,len(seq)-2)
print("Unequal-power exact results:", dict(stats))
```
