```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Normalize lambda_8=mu_8=0 by determinant twists. The rank-1 and
# rank-7 Weyl inequalities at eta=2 force 2 <= s_i <= mu_1-2,
# s=nu-lambda. Delta_1=2 fixes s_1=mu_1-2. Thus testing widths 4,5
# exhausts those widths, not just small lambda or binary lambda gaps.
def cost(bits):
    run = total = 0
    for bit in bits:
        run = 0 if bit else run+1
        total += run
    return total

def arrays(s, m, g, cap=4):
    # Right-to-left LR reading word, with previous-row column alignment
    # determined by g[i-1]=lambda[i-1]-lambda[i].
    n = len(s)
    cells = [(i,j) for i in range(n) for j in reversed(range(s[i]))]
    above, right = [], []
    indices = {ij:k for k,ij in enumerate(cells)}
    for i,j in cells:
        above.append(indices.get((i-1,j-g[i-1]),-1) if i else -1)
        right.append(indices.get((i,j+1),-1))
    w = [-1]*len(cells)
    used = [0]*n
    ans = []
    def visit(k):
        if k == len(w):
            ans.append(tuple(w))
            return
        i,j = cells[k]
        lo = 0 if above[k]<0 else w[above[k]]+1
        hi = i if right[k]<0 else w[right[k]]
        for x in range(lo,hi+1):
            if used[x]==m[x] or (x and used[x-1]==used[x]):
                continue
            used[x]+=1
            w[k]=x
            visit(k+1)
            used[x]-=1
            if len(ans)==cap:
                return
    visit(0)
    return ans

def nongaps(m):
    return tuple(int(a>b) for a,b in zip(m,m[1:]))

@lru_cache(None)
def classes(s,cm):
    # g_i=t_i or g_i>=t_i+1, t_i=max(0,s_{i+1}-s_i).
    # In each cell both wall patterns and the possible support for a
    # four-row doubled profile are constant. Increasing any g_i
    # only relaxes column strictness and preserves distinct tableaux.
    t = tuple(max(0,b-a) for a,b in zip(s,s[1:]))
    out = []
    for z in product(range(2),repeat=7):
        g = tuple(a+b for a,b in zip(t,z))
        lg = tuple(v>0 for v in g)
        ng = tuple(v+a-b>0 for v,a,b in zip(g,s,s[1:]))
        cl,cn = cost(lg),cost(ng)
        if sum(lg)>=4 and max(cl,cn)<=9 and cl+cm+cn<=13:
            mask = sum(bit<<i for i,bit in enumerate(z))
            out.append((mask,g))
    return sorted(out, key=lambda a:(a[0].bit_count(),a[0]))

def part(g):
    return tuple(sum(g[i:]) for i in range(8))

def search(W):
    contents = {}
    for mid in combinations_with_replacement(range(W+1),6):
        m=(W,)+mid[::-1]+(0,)
        if m[0]-m[1]>1: continue   # first-turn exclusion
        cm=cost(nongaps(m))
        if cm<=9: contents.setdefault(sum(m),[]).append((m,cm))
    C=Counter()
    low=Counter()
    example=None
    for tail in product(range(2,W-1),repeat=7):
        s=(W-2,)+tail
        for m,cm in contents.get(sum(s),()):
            delta=tuple(sum(m[:r])-sum(s[:r]) for r in range(1,8))
            if min(delta)<2 or max(delta)<4: continue
            good=[]
            for mask,g in classes(s,cm):
                C["cells"]+=1
                if any(h&mask==h for h in good):
                    C["superset of a four-tableau boundary"]+=1
                    continue
                ws=arrays(s,m,g)
                C["minimum boundaries enumerated"]+=1
                if len(ws)==4:
                    good.append(mask)
                    C["four witnesses at minimum"]+=1
                else:
                    low[len(ws)]+=1
                    if example is None:
                        a=part(g)
                        example=(a,m,tuple(x+y for x,y in zip(a,s)),len(ws))
    print("mu_1 =",W, dict(C), "unresolved cells by exact count at minimum:",
          sorted(low.items()), "first unresolved:",example, flush=True)

start=monotonic()
for W in (4,5):
    search(W)
print("elapsed seconds:",round(monotonic()-start,2))
```
