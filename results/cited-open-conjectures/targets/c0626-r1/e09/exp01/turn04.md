```python
from itertools import combinations, permutations, product, combinations_with_replacement
from functools import reduce
from operator import xor
from collections import Counter

P = range(9)
U = range(1,8)
A = [[3*((i//3+j//3)%3)+(i%3+j%3)%3 for j in P] for i in P]
N = [3*((-(i//3))%3)+(-(i%3))%3 for i in P]
cap = (0,1,3,4)
H = tuple(i for i in P if N[i] not in cap)
quads = [q for q in combinations(U,4) if reduce(xor,q)==0]
inv = {tuple(sum(s[j-1] for j in q)%3 for q in quads):s
       for s in product(range(3),repeat=7)}
group = [tuple(((a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0))-1 for i in U)
         for a,b,c in permutations(U,3) if a^b!=c]
assert len(inv)==2187 and len(group)==168

# Every maximal pairing of a 6-zero-free 23-term kernel must have
# four cap sites twice each: eight triple-free pair sums, site cap two.
caps = [t for t in combinations(P,4)
        if all(A[A[i][j]][k]!=0 for i,j,k in combinations(t,3))]
assert not any(all(A[A[i][j]][k]!=0 for i,j,k in combinations(t,3))
               for t in combinations(P,5))
print("four-point caps:",len(caps),flush=True)

# Changing the singleton of an odd label changes just one pair sum.
# All site counts stay even, so all terms of that label are identical.
# Re-pairing four terms of the even label also preserves their two pair
# sums as an unordered multiset: parity forces this for distinct sums;
# for equal sums the new equal sum is forced by the total in F_3^2.
# Check the resulting local endpoint classification exhaustively.
for w,x,y,z in combinations_with_replacement(P,4):
    partitions = {tuple(sorted(v)) for v in [(A[w][x],A[y][z]),
                                               (A[w][y],A[x][z]),
                                               (A[w][z],A[x][y])]}
    assert (len(partitions)==1)==(max(Counter((w,x,y,z)).values())>=3)

FULL = (1<<72)-1
def mask(f): return sum(1<<g for g in range(72) if f(g))
lo = [mask(lambda g,b=b: not ((g//9)>>b)&1) for b in range(3)]
cx = [mask(lambda g,i=i:g%3==i) for i in range(3)]
cy = [mask(lambda g,i=i:(g%9)//3==i) for i in range(3)]
def shift(v,g):
    z,s=divmod(g,9); y,x=divmod(s,3)
    if x==1: v=((v&(FULL^cx[2]))<<1)|((v&cx[2])>>2)
    if x==2: v=((v&(FULL^cx[0]))>>1)|((v&cx[0])<<2)
    if y==1: v=((v&(FULL^cy[2]))<<3)|((v&cy[2])>>6)
    if y==2: v=((v&(FULL^cy[0]))>>3)|((v&cy[0])<<6)
    for b in range(3):
        if z>>b&1:
            t=9<<b
            v=((v&lo[b])<<t)|((v&(FULL^lo[b]))>>t)
    return v
def push(d,g):
    if (d[5]>>(9*(g//9)+N[g%9]))&1: return None
    return (1,)+tuple(d[k]|shift(d[k-1],g) for k in range(1,6))
def extend(d,gs):
    for g in gs:
        d=push(d,g)
        if d is None: break
    return d

# Enumerate the even label's terms, together with the four residual
# pair counts after they have been paired. There are at most three
# pairs at that label: all but one endpoint must have one common site.
even = [((),(2,2,2,2))]
for k in range(1,4):
    for x,y in product(P,repeat=2):
        if k==1 and y<x: continue
        sums=[A[x][x]]*(k-1)+[A[x][y]]
        if all(t in cap and sums.count(t)<=2 for t in sums):
            even.append(((x,)*(2*k-1)+(y,),tuple(2-sums.count(t) for t in cap)))
assert len({tuple(sorted(gs)) for gs,_ in even})==len(even)

seen=set(); stats=Counter(); patterns=Counter(); first=None
for qs in product(H,repeat=7):
    a=inv[tuple(v//3 for v in qs)]; b=inv[tuple(v%3 for v in qs)]
    s=tuple(3*x+y for x,y in zip(a,b))
    if s in seen: continue
    orbit={tuple(s[i] for i in p) for p in group}
    seen.update(orbit)
    singles=tuple(9*i+s[i-1] for i in U)
    base=extend((1,0,0,0,0,0),singles)
    assert base is not None
    labels=[tuple(g for g in singles if N[g%9]==t) for t in cap]
    found=[0]
    def finish(d,j,gs,c):
        global first
        if j==4:
            assert len(gs)==23
            found[0]+=1
            shape=tuple(sorted(Counter(g//9 for g in gs).values()))
            patterns[shape]+=len(orbit)
            if first is None: first=tuple(sorted(Counter(gs).items()))
            return
        for picks in combinations_with_replacement(labels[j],c[j]):
            extra=tuple(g for g in picks for _ in range(2))
            nd=extend(d,extra)
            if nd is not None: finish(nd,j+1,gs+extra,c)
    for eg,c in even:
        if any(n and not L for n,L in zip(c,labels)): continue
        d=extend(base,eg)
        if d is not None: finish(d,0,singles+eg,c)
    stats['singleton orbits']+=1
    stats['viable singleton orbits']+=bool(found[0])
    stats['viable singleton assignments']+=len(orbit)*bool(found[0])
    stats['23-term multisets, fixed cap and missing label']+=len(orbit)*found[0]
assert len(seen)==5**7
print(dict(stats))
print("binary multiplicity shapes, weighted counts:",sorted(patterns.items()))
print("first six-free 23-kernel (9*binary+site, multiplicity):",first)
if first:
    d=[[0]*72 for _ in range(13)]; d[0][0]=1
    for g,m in first:
        for _ in range(m):
            for k in range(12,0,-1):
                for h,v in enumerate(d[k-1]):
                    d[k][9*((g//9)^(h//9))+A[g%9][h%9]]+=v
    print("first kernel indexed N6, N12:",d[6][0],d[12][0])
```
