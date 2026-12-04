```python
from collections import Counter, defaultdict
from itertools import product
from math import comb, gcd, isqrt, log
from time import monotonic

# Unrestricted signature enumeration. A block can be assigned at once if
# deleting it increases the gcd of the remaining binomial coefficients.
# Build two tables of signed sums per block and join modulo that new gcd.
def prime_list(n):
    return [p for p in range(2, n+1) if all(p%d for d in range(2,isqrt(p)+1))]

def half_sums(indices, b):
    states = [(0, ())]
    for j in indices:
        v = j+1
        states += [(x+b[j], s+(v,)) for x,s in states] + [
                  (x-b[j], s+(-v,)) for x,s in states]
    return states

def solve(m, budget):
    start = monotonic()
    h = m//2
    b = [comb(m,j) for j in range(h)]
    target = comb(m,h)//2
    primes = prime_list(m)
    rem = list(range(h))
    plan = []
    while rem:
        g = gcd(*(b[j] for j in rem))
        if len(rem) <= 16:
            group = tuple(rem)
        else:
            candidates = {(rem[-1],), (rem[0],)}
            for p in primes:
                block = tuple(j for j in rem if (b[j]//g)%p)
                if 0 < len(block) <= 16:
                    candidates.add(block)
            def score(C):
                S = set(C)
                G = gcd(*(b[j] for j in rem if j not in S))
                # Estimate the log branching per assigned sign. Archimedean
                # mass reduction also helps when taking the largest weights.
                total = sum(b[j] for j in rem)
                left = total - sum(b[j] for j in C)
                return (log(G//g) + log(total/left))/len(C), -len(C), C
            group = max(candidates, key=score)
        taken = set(group)
        rem = [j for j in rem if j not in taken]
        G = gcd(*(b[j] for j in rem))
        cut = len(group)//2
        left = half_sums(group[:cut], b)
        table = defaultdict(list)
        for x,s in half_sums(group[cut:], b):
            table[x%G if G else x].append((x,s))
        plan.append((left,table,G,sum(b[j] for j in rem)))
    nodes = 0
    sigs = []
    class Limit(Exception): pass
    def visit(i,r,parts):
        nonlocal nodes
        nodes += 1
        if nodes % 2048 == 0 and monotonic()-start > budget:
            raise Limit
        if i==len(plan):
            assert not r
            sigs.append(tuple(sorted((v for a in parts for v in a),key=abs)))
            return
        left,table,G,mass = plan[i]
        for x,s in left:
            z = r-x
            for y,t in table.get(z%G if G else z, ()):
                if abs(z-y) <= mass:
                    visit(i+1, z-y, parts+(s,t))
    try:
        visit(0,target,())
    except Limit:
        return None,nodes
    assert len(set(sigs)) == len(sigs)
    return sigs,nodes

def prefix(m, sig, other, flip):
    h = m//2
    edges = [{abs(v)-1: f*(1 if v>0 else -1) for v in a}
             for a,f in ((sig,1),(other,flip))]
    w = [0]*(m+2)
    w[h],w[h+1] = -1,-flip
    pending = [h,h+1]
    while pending:
        k = pending.pop()
        for i in (0,1):
            j = k-i
            if j<0 or j>m or j==h:
                continue
            d = edges[i].get(min(j,m-j),0)
            if d and w[k]!=d:
                return
            l = i+m-j
            s = d or -w[k]
            if w[l] and w[l]!=s:
                return
            if not w[l]:
                w[l]=s
                pending.append(l)
    assert all(w)
    return tuple(w)

def check(m,sigs,stats):
    stats["sigs"] += len(sigs)
    h = m//2
    row = [comb(m,j) for j in range(m+1)]
    for sig in sigs:
        assert 2*sum((1 if x>0 else -1)*row[abs(x)-1] for x in sig)==row[h]
    for a,b,f in product(sigs,sigs,(-1,1)):
        stats["ordered signed pairs"] += 1
        w = prefix(m,a,b,f)
        if w is None:
            continue
        stats["compatible prefixes"] += 1
        assert all(sum(x*y for x,y in zip(row,w[i:]))==0 for i in (0,1))
        for d in (2,3):
            n=m+d
            for ext in product((-1,1), repeat=d-1):
                support=[k for k,x in enumerate(w+ext) if x==1-2*(k%2)]
                if len(support) in (0,n+1):
                    stats[(d,"constant")] += 1
                    continue
                W=[(-1)**k*comb(n,k) for k in support]
                M=tuple(sum(y*(2*k-n)**j for y,k in zip(W,support)) for j in range(4))
                r=next((j for j in range(4) if M[j]),4)
                stats[(d,r)] += 1
                if r==4:
                    print("HIT",n,support,M,flush=True)

start=monotonic()
stats=Counter()
done=[]
deferred=[]
control=Counter()
for m in range(2,211,2):
    if monotonic()-start>225:
        break
    sigs,nodes=solve(m,2.5)
    if sigs is None:
        deferred.append(m)
        continue
    check(m,sigs,control if m<=60 else stats)
    if m>60:
        done.append(m)
        if len(sigs)>1:
            print("m, all normalized signatures, search nodes:", m,len(sigs),nodes,flush=True)
    if m==60:
        assert control["sigs"]==51 and control["compatible prefixes"]==32
print("Complete unrestricted rows beyond m=60:",done)
print("Timed-out rows, excluded from counts:",deferred)
print("Only completed rows beyond m=60:",dict(stats))
print("seconds:",round(monotonic()-start,1))
```
