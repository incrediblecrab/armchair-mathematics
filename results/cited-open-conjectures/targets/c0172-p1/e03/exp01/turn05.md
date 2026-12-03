```python
from collections import Counter, defaultdict
from itertools import combinations
from time import monotonic

# Count the original (untrimmed) experiments, and check the tail-placement
# bijection against a separate direct census at every requested stack order.
start = monotonic()

def bit(vs):
    return sum(1 << v for v in set(vs))

def census(n):
    F = sorted([(0,1,2),(n-3,n-2,n-1)] +
               [(i,i+d,i+3) for i in range(n-3) for d in (1,2)])
    inc = defaultdict(list)
    for i,f in enumerate(F):
        for e in combinations(f,2):
            inc[e].append(i)
    D = [set() for f in F]
    for i,j in inc.values():
        D[i].add(j)
        D[j].add(i)
    V = list(map(bit,F))
    dm = [bit(s) for s in D]
    allv = (1<<n)-1
    caps = (F.index((0,1,2)),F.index((n-3,n-2,n-1)))
    result = Counter()
    direct = Counter()
    for c,f in enumerate(F):
        mirror = tuple(n-1-v for v in reversed(f))
        assert mirror!=f
        if mirror<f:
            continue
        arms = [(i,) for i in sorted(D[c])]
        Q = {c,*D[c]}
        W = bit(v for i in Q for v in F[i])
        if W.bit_count()!=6 or any(len(Q&D[i])!=1 for i in D[c]):
            continue
        def extend(k,Q,W):
            if k==3:
                yield tuple(arms),Q,W
                return
            yield from extend(k+1,Q,W)
            old = arms[k]
            if len(old)<4:
                for j in sorted(D[old[-1]]-Q):
                    if D[j]&Q=={old[-1]} and (V[j]&~W).bit_count()==1:
                        arms[k] = old+(j,)
                        yield from extend(k,Q|{j},W|V[j])
                        arms[k] = old
        for ar,Q,W in extend(0,Q,W):
            aq = tuple(bit(a) for a in ar)
            M = bit(Q)
            lens = tuple(sorted(map(len,ar)))
            # Orientation-independent hole pair, but different pairs count
            # even if they yield isomorphic graphs after filling.
            pool = []
            for i,j in inc.values():
                p = (1<<i)|(1<<j)
                if p&M:
                    continue
                sides = sum(1<<k for k,a in enumerate(aq) if (dm[i]|dm[j])&a)
                if sides:
                    pool.append((p,sides,V[i]|V[j]))
            nf = len(F)-len(Q)-4
            matches = 0
            for (p,si,b),(q,sj,d) in combinations(pool,2):
                if p&q or (si|sj).bit_count()<2:
                    continue
                matches += 1
                touched = W|b|d
                if touched&1 and touched&(1<<(n-1)):
                    patch = M|p|q
                    free = sum(not(patch&(1<<i)) for i in caps)
                    result[n,free,nf,lens] += 2
            direct[nf,lens] += 2*matches
    return +result,+direct

cores = Counter()
observed = {}
for n in range(6,29):
    C,observed[n] = census(n)
    cores.update(C)

def expanded(n):
    out = Counter()
    for (w,free,f,lens),count in cores.items():
        d = n-w
        if d<0:
            continue
        placements = 1 if d==0 or free==1 else (d+1 if free==2 else 0)
        if placements:
            out[f+2*d,lens] += placements*count
    return out

def totals(hist,distinct=False):
    a=b=0
    for (nf,lens),cnt in hist.items():
        if not distinct or len(set(lens))==3:
            a += cnt
            b += cnt<<nf
    return a,b

for n,H in observed.items():
    assert expanded(n)==H, (n,expanded(n)-H,H-expanded(n))

assert sum(cores.values())==117608
assert sum(count<<f for (w,k,f,l),count in cores.items())==4044966722
print("tail bijection checked directly for every order 6..28, stratified by",
      "arm-length multiset and number of markable faces")
A=B=X=Y=0
for n in range(16,25):
    a,b = totals(observed[n])
    x,y = totals(observed[n],True)
    A+=a; B+=b; X+=x; Y+=y
    print("order",n,"geometries",a,"markings",b,"all-distinct arms",x,y)
print("16..24 totals",A,B,"distinct arms",X,Y)
print("trimmed cores by number of expandable ends",
      sorted((k,sum(ct for (w,s,f,l),ct in cores.items() if s==k)) for k in range(3)))
mx=max(w for w,k,f,l in cores)
print("max core width",mx)
a,b=totals(expanded(mx+1))
c,d=totals(expanded(mx+2))
assert d%4==0
print("for n =",mx+1,"+ k, k>=0: geometries =",a,"+",c-a,
      "*k ; markings = 4**k * (",b,"+",d//4-b,"*k )")
print("seconds",round(monotonic()-start,1))
```
