```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

B = tuple(x | (1 << i) for i,x in enumerate((164,305,168,338,329,196,148,38,11)))
I = range(9)
F = 511
BT = tuple(sum(((x >> j) & 1) << i for i,x in enumerate(B)) for j in I)
pc = int.bit_count
triples = list(combinations(I,3))

def subsets(n):
    return [s for s in range(1,1<<n)]
def unions(a):
    d = [0]*(1<<len(a))
    for s in range(1,len(d)):
        h = s & -s
        d[s] = d[s^h] | a[h.bit_length()-1]
    return d

# For an arc witness let T be its row shore and Z its column shore:
# |T|+|Z|=13 and there is exactly one entry in T x Z.
# If a U-entry is witnessed and Z has a right column, put
# A=T intersect top rows, W=Z intersect right columns. Then
# |N_U(A)| >= |A|+3, |N_V^t(W)| >= |W|+3. Their respective
# overlaps with Z_left and T_bottom have size at most 1 and 0.
# Summing forces equality in both inequalities. Hence the entry is
# marked already by A in U. Otherwise Z is wholly in the left half.
# This applies transposed to V. Check the seed expansion explicitly.
for seed in (B,BT):
    assert all(pc(v)>=pc(s)+3 for s,v in enumerate(unions(seed)) if 1<=pc(s)<=6)

@lru_cache(maxsize=200000)
def fill(rl,rh,cl,ch,t):
    if not 0<=t<=min(sum(rl),sum(cl)):
        return False
    if not rl:
        cs = cl+ch
        return t==0 and sum(rh)==sum(cs) and all(
            sum(rh[:k])<=sum(min(k,c) for c in cs) for k in range(1,len(rh)+1))
    r = rl[0]
    for x in range(max(0,r-sum(c>0 for c in ch)),min(r,t,sum(c>0 for c in cl))+1):
        y = r-x
        a = tuple(sorted((v-(j<x) for j,v in enumerate(cl)),reverse=True))
        b = tuple(sorted((v-(j<y) for j,v in enumerate(ch)),reverse=True))
        if fill(rl[1:],rh,a,b,t-x):
            return True
    return False

@lru_cache(maxsize=20000)
def sat6(opts):
    if not opts:
        return True
    if not opts[0]:
        return False
    m = opts[0]
    while m:
        h = m & -m
        m ^= h
        if sat6(tuple(sorted((o & ~h for o in opts[1:]),key=pc))):
            return True
    return False

def half(seed,exc):
    result = []
    for deleted in triples:
        A = [x for i,x in enumerate(seed) if i not in deleted]
        At = [sum(((x>>j)&1)<<i for i,x in enumerate(A)) for j in I]
        deg = list(map(pc,At))
        UA,UZ = unions(A),unions(At)
        fixed = [0]*6
        for s in subsets(6):
            if pc(UA[s])==pc(s)+3:
                for i,x in enumerate(A):
                    if s>>i&1:
                        fixed[i] |= x & ~UA[s^(1<<i)]
        # Represent sets of candidate Z by 512-bit integers.
        # t(Z) is the EXACT number of C-neighbors Z would have to use.
        # All residual column demands within Z must fit those t rows;
        # with demands nonnegative, the upper-capacity screen is necessary.
        sigZ = [0]*512
        bans = [[0]*7 for j in I]
        edgeZ = [[0]*9 for x in A]
        for z in subsets(9):
            t = pc(z)+3-pc(UZ[z])
            if not 0<=t<=9:
                continue
            h = 1<<z
            sigZ[z] = h
            for j in I:
                if z>>j&1:
                    for c in range(t+1,7):
                        bans[j][c] |= h
            for i,x in enumerate(A):
                y=x&z
                if pc(y)==1:
                    edgeZ[i][y.bit_length()-1] |= h
        allZ = sum(sigZ)
        by = {}
        for nlow in (range(2,6) if exc else range(1,5)):
            opts = [set(),set(),set()]
            for L in combinations(I,nlow):
                lm = sum(1<<j for j in L)
                ll = sum(pc(x&lm) for x in A if pc(x)==4)
                if ll>5:
                    continue
                mixed = tuple(sorted((x & ((F^lm) if pc(x)==4 else lm) for x in A),key=pc))
                for e in ([j for j in I if not lm>>j&1] if exc else [None]):
                    c = tuple(5-int(lm>>j&1)+int(e==j)-deg[j] for j in I)
                    if min(c)<0:
                        continue
                    key = (ll,tuple(sorted((c[j] for j in L),reverse=True)),
                           tuple(sorted((c[j] for j in I if not lm>>j&1),reverse=True)))
                    opts[0].add(key)
                    if not sat6(mixed):
                        continue
                    opts[1].add(key)
                    available = allZ
                    for j in I:
                        available &= ~bans[j][c[j]]
                    if any(not (available & edgeZ[i][j])
                           for i,x in enumerate(A) if pc(x)>4
                           for j in I if ((x & ~lm & ~fixed[i])>>j)&1):
                        continue
                    opts[2].add(key)
            by[nlow]=[sorted(o) for o in opts]
        result.append((sum(pc(x)==4 for x in A),by))
    return result

U,V = half(B,True),half(BT,False)
def passes(a,b):
    for f,cl,ch in a:
        for g,rl,rh in b:
            if f+g>5:
                break
            if fill(rl,rh,cl,ch,5-f-g):
                return True
    return False

counts = [Counter() for _ in range(3)]
remaining = []
for i,(a,us) in enumerate(U):
    for j,(b,vs) in enumerate(V):
        for level in range(3):
            if not passes(us[8-b][level],vs[7-a][level]):
                break
            counts[level][a,b]+=1
        else:
            remaining.append((i,j))
print("degree feasible / also six mixed partners per fixed half / also every fixed HH entry individually markable in relaxation:",
      [sum(c.values()) for c in counts])
print("by retained low counts:",[(k,*(c[k] for c in counts)) for k in sorted(counts[0])])
print("surviving distinct deletion triples per side:",len({i for i,j in remaining}),len({j for i,j in remaining}))
print("first remaining deletion triples:",[(triples[i],triples[j]) for i,j in remaining[:10]])
```
