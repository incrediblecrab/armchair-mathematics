```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Independent verifier: no SAT, integer solver, or assumptions about their output.
# A surviving capacity must destroy every compatible template within its deletion budget.
seeds = """220002200110020000000 001122022110000000000 000012000000222102000
010122202110000000000 000012000000000210222 000222000000000012102
000012012212100000000 000000000000000222222 000012000000012021210
000012000120102210000 000000000000000000000 000000000001122101100
110001100010001000000 000000000000201000102 000000000002121010020
000000000000000111111 000000000000000102201 000000000000111000111
000000010022001000000""".split()
E = tuple(combinations(range(7),2))
P = [tuple(E.index(tuple(sorted((f[i],f[j])))) for i,j in E)
     for p in permutations(range(3)) for l in permutations(range(3,7)) for f in [p+l]]
templates = {}
for k,s in enumerate(seeds):
    assert len(s)==21
    for p in P:
        x = tuple(int(s[i]) for i in p)
        d = tuple(sum(v for v,e in zip(x,E) if j in e) for j in range(7))
        assert not any(v%3 for v in d) and sum(x)%3==0
        sig = (sum(x)//3,tuple(v//3%3 for v in d[:3]))
        templates[x] = (sig,k)
items = sorted(templates.items(),key=lambda z:(sum(bool(v) for v in z[0]),sum(z[0]),z[0]))
assert len(items)==781
K = [[0,0,0] for e in E]
bits = {}
orbits = [0]*len(seeds)
branches = []
for j,(x,(sig,k)) in enumerate(items):
    bits[sig] = bits.get(sig,0) | 1<<j
    orbits[k] |= 1<<j
    branch = []
    for i,v in enumerate(x):
        if not v: continue
        need = 3-v
        branch.append((i,need))
        for t in range(need,3):
            K[i][t] |= 1<<j
    branches.append(tuple(branch))

rows = []
for F in range(3):
    for c in combinations_with_replacement(product(range(3),repeat=2),3):
        q = F+sum(a+b for a,b in c)
        budget = 3*q-24
        if budget<0: continue
        mask = 0
        for y in product(*(range(a+1) for a,b in c)):
            for z in product(*(range(b+1) for a,b in c)):
                h = tuple((v-sum(y)-w)%3 for v,w in zip(y,z))
                for t in range(F+1):
                    mask |= bits.get((12-sum(y)-sum(z)-t,h),0)
        rows.append((mask,budget))

def hardest(rows):
    distinct = set(rows)
    return sorted(((m,b) for m,b in distinct
                   if not any(n & ~m==0 and a>=b and (n,a)!=(m,b) for n,a in distinct)),
                  key=lambda p:(p[0].bit_count(),-p[1]))

def verify(allowed):
    cases = hardest([(m&allowed,b) for m,b in rows])
    nodes = 0
    @lru_cache(maxsize=200000)
    def covered(m,b,reduced):
        nonlocal nodes
        nodes += 1
        if not m: return False
        # Branch on an intact witness. Every way of killing it must reduce
        # some positive edge to strictly below its required multiplicity.
        j = (m & -m).bit_length()-1
        for i,t in branches[j]:
            cost = t-((reduced>>i)&1)
            assert cost>0
            if cost<=b and not covered(m & ~K[i][t],b-cost,reduced | 1<<i):
                return False
        return True
    result = all(covered(m,b,0) for m,b in cases)
    covered.cache_clear()
    return result,len(cases),nodes

start = monotonic()
allowed = (1<<len(items))-1
result = verify(allowed)
print("independent exhaustive check (success, undominated cases, branch nodes):",result,flush=True)
assert result[0] and len(rows)==206
kept = set(range(len(seeds)))
for k in sorted(kept,key=lambda k:-orbits[k].bit_count()):
    if monotonic()-start>160: break
    if verify(allowed & ~orbits[k])[0]:
        allowed &= ~orbits[k]
        kept.remove(k)
print("sufficient templates in lexicographic K7 edge order:",[seeds[i] for i in sorted(kept)])
print("their distinct images:",allowed.bit_count(),"final independent check:",verify(allowed))
print("classes by residual deletion budget:",sorted(Counter(b for m,b in rows).items()))
```
