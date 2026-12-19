```python
from pathlib import Path
work = Path("/tmp/g35-standard-qih733cf")
(work/"straight.py").write_text(r'''
from base import *
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter

# Each flag minor uses the first h rows. IDs sort by decreasing h, then by column word.
words = [t for h in range(6,0,-1) for t in combinations(range(6),h)]
wid = {w:i for i,w in enumerate(words)}
height = [len(w) for w in words]
def canon(w):
    if len(set(w)) < len(w):
        return -1,0
    return wid[tuple(sorted(w))], (-1)**sum(x>y for i,x in enumerate(w) for y in w[i+1:])

def pair_rules():
    groups = defaultdict(list)
    for i,j in combinations_with_replacement(range(len(words)),2):
        a,b = words[i],words[j]
        groups[len(a),len(b),tuple(sorted(a+b))].append((i,j))
    out = {}
    for (_,_,_),group in groups.items():
        def diag(ij):
            a,b = map(words.__getitem__,ij)
            return tuple(tuple(sorted((x,b[h]))) if h<len(b) else (x,) for h,x in enumerate(a))
        std = sorted((ij for ij in group if all(x<=y for x,y in zip(words[ij[0]],words[ij[1]]))), key=diag)
        bad = sorted(set(group)-set(std))
        if not bad:
            continue
        equations = []
        for ij in std:
            choices = [[row, row[::-1]] if len(set(row))==2 else [row] for row in diag(ij)]
            lookup = Counter()
            for v in product(*choices):
                i,s = canon(tuple(row[0] for row in v))
                j,t = canon(tuple(row[1] for row in v if len(row)>1))
                if s and t:
                    lookup[i,j] += s*t
            equations.append(lookup)
        for h,eq in enumerate(equations):
            assert eq[std[h]]==1 and not any(eq[k] for k in std[h+1:])
        for ij in bad:
            expansion = {}
            for dest,eq in zip(std,equations):
                c = eq[ij] - sum(x*eq[k] for k,x in expansion.items())
                if c:
                    expansion[dest]=c
            assert expansion and all(k[0]<ij[0] for k in expansion)
            out[ij] = tuple(expansion.items())
    return out

RULE = pair_rules()
@lru_cache(maxsize=180000)
def straight(t):
    for h in range(1,len(t)):
        rel = RULE.get((t[h-1],t[h]))
        if rel is not None:
            prefix = t[:h-1]+t[h+1:]
            acc = defaultdict(int)
            for pair,c in rel:
                for u,v in straight(tuple(sorted(prefix+pair))):
                    acc[u] += c*v
            return tuple((u,v) for u,v in acc.items() if v)
    return ((t,1),)

def tab(gt):
    top = gt[-1]
    cols=[[] for _ in range(top[0])]
    for label,row in enumerate(gt):
        prev = gt[label-1]+(0,) if label else (0,)
        for i,k in enumerate(row):
            for j in range(prev[i],k):
                cols[j].append(label)
    return tuple(wid[tuple(c)] for c in cols)

PERMS = [tuple(s)+(3,4,5) for s in permutations((0,1,2))]
PM = [[canon(tuple(g[k] for k in w)) for w in words] for g in PERMS]
# 6P = 2*id + 2*(12) - (13) - (23) - (123) - (132).
pc = [2 if g[2]==2 else -1 for g in PERMS]
def proj(t,shift):
    acc=defaultdict(int)
    for g,c in zip(PERMS,pc):
        pi = PERMS.index(tuple(g[k] for k in PERMS[shift]))
        mapped = [PM[pi][i] for i in t]
        a = c*prod(s for i,s in mapped)
        for u,v in straight(tuple(sorted(i for i,s in mapped))):
            acc[u] += a*v
    return {u:c for u,c in acc.items() if c}

def content(gt):
    ss=[0]+[sum(row) for row in gt]
    return tuple(b-a for a,b in zip(ss,ss[1:]))

def basis(lam):
    # For equal triples choose independent 6P columns mod p. For one pair
    # start with the repeated weight at 1,2 and shift its singleton by (23).
    ans=[]
    piv={}
    for u,v in source_groups(lam):
        for low in gl3source(v):
            gt = low+(u,lam)
            a,b,c = content(gt)[:3]
            if a==b==c:
                shifts=(0,)
            elif a==b:
                shifts=(1,)
            elif a<b<c:
                shifts=(0,1)
            else:
                continue
            t=tab(gt)
            for s in shifts:
                col=proj(t,s)
                if a==b==c:
                    x={k:v%p for k,v in col.items() if v%p}
                    while x:
                        k=min(x)
                        if k not in piv:
                            inv=pow(x[k],-1,p)
                            piv[k]={i:v*inv%p for i,v in x.items()}
                            break
                        m=x[k]
                        for i,vv in piv[k].items():
                            z=(x.get(i,0)-m*vv)%p
                            if z: x[i]=z
                            else: x.pop(i,None)
                    if not x:
                        continue
                ans.append(((t,s),col))
    ans.sort(key=lambda pair:pair[0])
    assert len(ans)==sum(pdim(v) for u,v in source_groups(lam))
    return ans
''')
import sys,time
sys.path.insert(0,str(work))
from straight import *
print("quadratic relations",len(RULE),"largest tail",max(map(len,RULE.values())))
for lam in [(13,1,1,0,0),(10,4,1,0,0),(11,5,2,0,0),(6,4,3,3,2)]:
    start=time.monotonic()
    out=basis(lam)
    print(lam,len(out),sum(len(c) for _,c in out),"source terms",round(time.monotonic()-start,3),flush=True)
```
