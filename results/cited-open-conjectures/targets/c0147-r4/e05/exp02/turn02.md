```python
from collections import Counter
from functools import cache
from itertools import product

def test(k):
    mu = (2*k+2, *range(k+2, 0, -1))
    top = tuple(sum(w >= j for w in mu) for j in range(1, mu[0]+1))
    n = sum(mu)
    # By (2.5), maj <= sum(arms of mu), coinv <= sum(legs of mu), neg <= n.
    L = sum(w-j + k*(1+sum(v >= j for v in mu[i+1:]))
            for i,w in enumerate(mu) for j in range(1,w+1))
    E = L-n
    targets = [(h-s,s) for h in (k+6,k+7) for s in (3,4)]
    alt = ((1,0,1),(0,1,-1),(2,0,-1),(0,2,1),(2,1,1),(1,2,-1))
    needs = {(r+1-i,s-j) for r,s in targets for i,j,_ in alt}
    ymax = {z:max(y for y,v in needs if v == z) for _,z in needs}
    max_total = max(y+z for y,z in needs)

    def apply(a, factors, shift=0):
        b = a[:L+1-shift]
        for e,m in factors:
            assert e > 0
            if m > 0:
                for _ in range(m):
                    for i in range(len(b)-1,e-1,-1):
                        b[i] -= b[i-e]
            else:
                for _ in range(-m):
                    for i in range(e,len(b)):
                        b[i] += b[i-e]
        return [0]*shift + b

    @cache
    def hooks(sh):
        return {(i,j):(k*(w-j)+leg+1,k*(w-j+1)+leg)
                for i,w in enumerate(sh) for j in range(1,w+1)
                for leg in [sum(v >= j for v in sh[i+1:])]}

    @cache
    def children(sh):
        ans = []
        for row in product(*(range(v,w+1) for w,v in zip(sh,sh[1:]+(0,)))):
            min_total = n-sum(row[:k])
            if min_total <= max_total:
                inner = tuple(w for w in row if w)
                ans.append((inner,sum(sh)-sum(inner),min_total,n-sum(row[:2*k])))
        return ans

    @cache
    def psi(out,inn):
        pad = inn+(0,)*(len(out)-len(inn))
        cols = {j for u,v in zip(out,pad) for j in range(v+1,u+1)}
        f = Counter()
        for i,(u,v) in enumerate(zip(out,pad)):
            if u != v:
                for j in range(1,v+1):
                    if j not in cols:
                        a,b = hooks(inn)[i,j]
                        c,d = hooks(out)[i,j]
                        f[a] += 1
                        f[b] -= 1
                        f[c] -= 1
                        f[d] += 1
        return tuple((e,m) for e,m in f.items() if m)

    def add(table,key,b):
        old = table.get(key)
        table[key] = b if old is None else [x+y for x,y in zip(old,b)]

    one = [1]+[0]*L
    states = {(top,0):one}
    for step in range(1,2*k+1):
        is_z = step <= k
        p = (-step) % k
        nxt = {}
        for (out,z),a in states.items():
            for inn,d,min_total,min_z in children(out):
                if len(inn) > 3*k-step:
                    continue
                zz = z+d if is_z else z
                if is_z:
                    if min_z > max(ymax):
                        continue
                elif zz not in ymax or min_total-zz > ymax[zz]:
                    continue
                if step == 2*k and (n-sum(inn)-zz,zz) not in needs:
                    continue
                add(nxt,(inn,zz),apply(a,psi(out,inn),p*d))
        states = nxt

    mono = {}
    for (eta,z),a in states.items():
        assert len(eta) <= k
        f = Counter()
        for (i,j),(c,_) in hooks(eta).items():
            f[k*j-i] += 1
            f[c] -= 1
        add(mono,(n-sum(eta)-z,z),apply(a,f.items(),sum(i*w for i,w in enumerate(eta))))

    norm = Counter(c for c,_ in hooks(top).values())
    norm[1] -= n
    zero = [0]*(L+1)
    print("k, mu, n, numerator bound, quotient bound:",k,mu,n,L,E,flush=True)
    for r,s in targets:
        a = zero.copy()
        for i,j,sign in alt:
            b = mono.get((r+1-i,s-j),zero)
            a = [x+sign*y for x,y in zip(a,b)]
        a = apply(a,norm.items())
        # The numerator has degree <= L. These n exact zeros certify
        # (1-q)^n times the degree-E truncation equals the entire numerator.
        assert len(a) == L+1 and a[E+1:] == [0]*n
        a = a[:E+1]
        assert a == a[::-1]
        nonzero = [i for i,x in enumerate(a) if x]
        lo,hi = nonzero[0],nonzero[-1]
        print(dict(lambda_prime=(n-r-s,r,s), support_endpoints=(lo,hi),
                   first_three=a[lo:lo+3], min_through_80=min(a[:81]),
                   at_80=a[80], min_inside=min(a[lo:hi+1]),
                   internal_zeros=a[lo:hi+1].count(0),
                   positive_count=sum(x>0 for x in a),
                   first_negative=next(((i,x) for i,x in enumerate(a) if x<0),None),
                   center_coefficient=a[E//2],
                   strict_rise_to_center=all(a[i]<a[i+1] for i in range(lo,E//2))),
              flush=True)

for k in (3,4):
    test(k)
```
