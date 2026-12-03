```python
from itertools import product, combinations
from collections import defaultdict, Counter

w = (0,1,4,11,22,35,34)
parts = defaultdict(list)
def gen(p=(), cost=0):
    parts[sum(p)].append((p,cost))
    for j in range(p[-1] if p else 1,7):
        if len(p)<15 and cost+w[j]<40:
            gen(p+(j,),cost+w[j])
gen()
profiles = [tuple(-v for v in reversed(n))+(0,)*(15-len(n)-len(p))+p
            for bucket in parts.values() for p,pc in bucket for n,nc in bucket
            if len(n)+len(p)<=15 and pc+nc<40]
def lengths(n):
    if n==0:
        yield ()
    for k in range(3,n+1):
        for rest in lengths(n-k):
            yield (k,)+rest
lists = [L for L in lengths(15) if len(L)>=2]
holes = {t:{sum(j*(3-j) for j in q) for q in product(range(4),repeat=5)
            if sum(q)==t and 2*max(q)<=t} for t in range(3,13)}
surv = Counter()
five = set()
for x in profiles:
    for L in lists:
        a,b = L[0],L[-1]
        A = [h for h in holes[a] if 2*sum(x[-a:])>=a*(15-a)-3*h]
        B = [h for h in holes[b] if -2*sum(x[:b])>=b*(15-b)-3*h]
        if not A or not B: continue
        surv[L]+=1
        if a==5: five.update((h,sum(x[-5:])) for h in A)
        if b==5: five.update((h,-sum(x[:5])) for h in B)
print("profiles",len(profiles),"ordered length lists",len(lists),
      "surviving lists with counts",sorted(surv.items()),
      "five-end (holes,score upper bound)",sorted(five),flush=True)
assert set(surv)<= {(5,10),(10,5)} and five=={(10,10)}

# Reverse all arcs if necessary to make the pentagon the source end.
# Its five colors in backbone order can be named 0,1,2,3,4.
# The crossing cut has 40 arcs and score sum 10, so exactly ten
# backward arcs. Each is preceded by a distinct hole under the pair
# shift. All ten holes must therefore be followed by backward arcs:
# at position j of the decagon the backward arc goes to (f[j+1]+1)%5.
def words(f=(), left=(2,2,2,2,2)):
    if len(f)==10:
        if f[-1]!=f[0]: yield f
        return
    for v,n in enumerate(left):
        if n and (not f or v!=f[-1]):
            yield from words(f+(v,),left[:v]+(n-1,)+left[v+1:])

def backbone_path(start,end,n):
    return [(start+k)%n for k in range((end-start)%n+1)]

tested = cyclic = 0
merges = Counter()
for f in words():
    cyclic += 1
    g = tuple((f[(j+1)%10]+1)%5 for j in range(10))
    if any(v==u for v,u in zip(f,g)): continue
    tested += 1
    pairs = [(j,k) for j,k in combinations(range(10),2)
             if f[j]!=f[k] and f[k]!=g[j] and f[j]!=g[k]]
    assert pairs, f
    merges[len(pairs)]+=1
    j,k = pairs[0]
    cycle = (backbone_path((f[j]+1)%5,f[k],5)
             +[5+v for v in backbone_path(j,(k-1)%10,10)]
             +backbone_path((f[k]+1)%5,f[j],5)
             +[5+v for v in backbone_path(k,(j-1)%10,10)])
    def arc(u,v):
        if u<5 and v<5: return v==(u+1)%5
        if u>=5 and v>=5: return (v-u)%10==1
        if u<5: return u not in (f[v-5],g[v-5])
        return v==g[u-5]
    assert sorted(cycle)==list(range(15))
    assert all(arc(u,v) for u,v in zip(cycle,cycle[1:]+cycle[:1]))
print("cyclic proper decagon words",cyclic,"saturation-compatible",tested,
      "four-jump Hamilton cycle verified for every compatible word",
      "merge-pair count distribution",sorted(merges.items()))
```
