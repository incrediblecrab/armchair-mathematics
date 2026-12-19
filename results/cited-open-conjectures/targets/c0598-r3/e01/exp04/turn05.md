```python
from itertools import combinations, product
from collections import Counter
from functools import reduce
from operator import or_

A = range(6)
D = tuple((a,b) for a,b in combinations(A,2) if b-a not in (1,5))
def orbit(S):
    return {tuple(sorted(tuple(sorted(((s*a+t)%6,(s*b+t)%6))) for a,b in S))
            for s in (1,-1) for t in A}
reps = sorted({min(orbit(S)) for m in range(10) for S in combinations(D,m)})

def domain(d,e):
    a,b = d[1]-d[0]==3, e[1]-e[0]==3
    if a and b: return (0,1,2,3)
    meet = not set(d).isdisjoint(e)
    if a!=b: return (0,3) if meet else (3,)
    opp = tuple(sorted((v+3)%6 for v in d))==e
    return (0,) if meet or opp else (3,)

def graph(S,code,w):
    pairs = list(combinations(range(len(S)),2))
    split = {v for p,m in zip(pairs,code) if m in (1,2) for v in p}
    F = []
    n = 6
    for i in range(len(S)):
        k = w if i in split else 1
        F.append(range(n,n+k))
        n += k
    B = [1<<v for v in range(n)]
    def edge(a,b):
        B[a] |= 1<<b
        B[b] |= 1<<a
    for a in A: edge(a,(a+1)%6)
    for (a,b),f in zip(S,F):
        for v in f: edge(v,a); edge(v,b)
        for u,v in combinations(f,2): edge(u,v)
    for (i,j),m in zip(pairs,code):
        if m:
            for a,x in enumerate(F[i]):
                for b,y in enumerate(F[j]):
                    if m & (1 if a==b else 2): edge(x,y)
    return B

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def has_p6(B):
    full = (1<<len(B))-1
    def dfs(v,U,depth):
        nxt = B[v] & U
        if depth==5: return bool(nxt)
        left = U & ~B[v]
        return any(dfs(z,left,depth+1) for z in bits(nxt))
    return any(dfs(v,full^(1<<v),1) for v in range(len(B)))

def game2(lo,hi,finish=False):
    n = len(lo)
    full = (1<<n)-1
    step = [list(bits(b)) for b in lo]
    W = [[a|b for b in lo] for a in lo]
    t = 1
    opening = None
    while True:
        if opening is None:
            opening = next(((t,i,row.index(full)) for i,row in enumerate(W) if full in row),None)
            if opening and not finish: return opening,None
        pre = {s:sum(1<<r for r in range(n) if hi[r]&~s==0) for s in set().union(*W)}
        R = [[pre[s] for s in row] for row in W]
        X = [[reduce(or_,(row[b] for b in js)) for js in step] for row in R]
        Y = [[W[i][j] | reduce(or_,(X[a][j] for a in step[i]))
              for j in range(n)] for i in range(n)]
        if Y==W:
            return opening,sum((full^s).bit_count() for row in W for s in row)
        W = Y
        t += 1

# Run 4 counted exactly this many P6-free singleton codes failing the
# conservative two-cop game, up to dihedral symmetry of the fibre subset.
target = Counter({3:4,4:4,5:12,6:12,7:12,8:4,9:4})
found = Counter()
residual = []
for r in range(13):
    if found==target: break
    for S in reps:
        m = len(S)
        if found[m]>=target[m]: continue
        opts = [domain(d,e) for d,e in combinations(S,2)]
        dia = [i for i,o in enumerate(opts) if len(o)==4]
        opt = [i for i,o in enumerate(opts) if len(o)==2]
        for extra in combinations(opt,r):
            base = [o[0] for o in opts]
            for i in extra: base[i]=3
            for dm in product((1,2,0,3),repeat=len(dia)):
                if found[m]>=target[m]: break
                code = base.copy()
                for i,x in zip(dia,dm): code[i]=x
                if has_p6(graph(S,code,2)): continue
                lo = graph(S,[3 if x==3 else 0 for x in code],1)
                hi = graph(S,[3 if x else 0 for x in code],1)
                if game2(lo,hi)[0] is None:
                    residual.append((S,tuple(code)))
                    found[m]+=1
print("independently recovered singleton failures by fibre count:",dict(sorted(found.items())))
assert found==target and len(set(residual))==52

agg = {w:Counter() for w in range(1,7)}
shape = Counter()
first = {}
for S,code in residual:
    mixed = any(x in (1,2) for x in code)
    mult = len(orbit(S))
    dmode = tuple(x for (d,e),x in zip(combinations(S,2),code)
                  if d[1]-d[0]==3 and e[1]-e[0]==3)
    passing = []
    for w in range(2 if mixed else 1,7):
        B = graph(S,code,w)
        if has_p6(B): break
        passing.append(w)
        op,reg = game2(B,B,True)
        assert bool(op)==(reg==0)
        # One cop cannot cover an anchor robber's three anchor replies
        # without occupying the robber's vertex.
        assert all(any(not (b>>a&1) for a in A) for b in B)
        assert all((B[a]&63)&~B[u] for a in A for u in range(len(B)) if a!=u)
        key = (op[0] if op else None,reg)
        agg[w][key]+=mult
        first.setdefault((w,op is None),(S,code,len(B),op,reg))
    shape[(tuple(sorted(dmode)),tuple(passing))]+=1
print("subset-representative counts by sorted diameter modes and passing widths:",dict(shape))
for w,H in agg.items():
    print("width",w,"labelled residuals by (optimal two-cop turns, two-cop evasion states):",dict(H))
for flag in (False,True):
    keys = [k for k in first if k[1]==flag]
    if keys:
        k = max(keys)
        print("representative at width",k[0],"(diagonals, lex-pair modes, folded order, opening, evasion size)",first[k])
```
