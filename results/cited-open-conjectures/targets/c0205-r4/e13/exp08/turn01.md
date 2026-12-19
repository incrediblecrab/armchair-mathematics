```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

masks = (164,305,168,338,329,196,148,38,11)
B = tuple(x | (1 << i) for i,x in enumerate(masks))
BT = tuple(sum(((x >> j) & 1) << i for i,x in enumerate(B)) for j in range(9))
I = tuple(range(9))
triples = list(combinations(I,3))
pc = int.bit_count

def half(seed, exceptional):
    out = []
    for deleted in triples:
        A = [x for i,x in enumerate(seed) if i not in deleted]
        low = [x for x in A if pc(x) == 4]
        assert all(pc(x) in (4,5) for x in A)
        d = tuple(sum((x >> j) & 1 for x in A) for j in I)
        opts = {}
        for nlow in range(1,6):
            sig = set()
            for L in combinations(I,nlow):
                lm = sum(1 << j for j in L)
                H = [j for j in I if not (lm >> j & 1)]
                ll = sum(pc(x & lm) for x in low)
                if ll > 5 or any(d[j] > 4 for j in L):
                    continue
                dl = tuple(sorted((4-d[j] for j in L),reverse=True))
                for e in H if exceptional else (None,):
                    dh = tuple(sorted((5+int(j==e)-d[j] for j in H),reverse=True))
                    if dh[-1] >= 0:
                        sig.add((ll,dl,dh))
            opts[nlow] = sorted(sig)
        out.append((len(low),opts))
    return out

# The only residual colour constraint is LL: HH-LL = 68-7*4-8*4 = 8.
# After deciding how many low columns each low row hits, use the largest
# remaining demands within each column class (the bipartite interchange
# argument). Once the low rows are placed, ordinary Gale-Ryser is exact.
@lru_cache(maxsize=200000)
def fill(rl,rh,cl,ch,t):
    if t < 0 or t > min(sum(rl),sum(cl)):
        return False
    if not rl:
        cs = cl+ch
        return (t == 0 and sum(rh) == sum(cs) and
                all(sum(rh[:k]) <= sum(min(k,c) for c in cs)
                    for k in range(1,len(rh)+1)))
    r = rl[0]
    for x in range(max(0,r-sum(c>0 for c in ch)),min(r,t,sum(c>0 for c in cl))+1):
        y = r-x
        a = tuple(sorted((v-(j<x) for j,v in enumerate(cl)),reverse=True))
        b = tuple(sorted((v-(j<y) for j,v in enumerate(ch)),reverse=True))
        if fill(rl[1:],rh,a,b,t-x):
            return True
    return False

U,V = half(B,True),half(BT,False)
def feasible(u,v):
    a,us = u
    b,vs = v
    for f,cl,ch in us[8-b]:
        for g,rl,rh in vs[7-a]:
            if f+g > 5:
                break
            if fill(rl,rh,cl,ch,5-f-g):
                return True
    return False

tested,passed = Counter(),Counter()
good = []
for i,u in enumerate(U):
    for j,v in enumerate(V):
        key = (u[0],v[0])
        tested[key] += 1
        if feasible(u,v):
            passed[key] += 1
            good.append((i,j))
print("seed+I", B, "transpose", BT)
print("degree-feasible deletion pairs",len(good),"of",len(triples)**2)
print("(retained low U rows, retained low V columns): feasible/tested")
print([(k,passed[k],tested[k]) for k in sorted(tested)])
print("first feasible deletion triples (0-based):",[(triples[i],triples[j]) for i,j in good[:5]])
print("residual DP",fill.cache_info())
```
