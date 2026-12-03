```python
from itertools import permutations, product
from collections import Counter

V = tuple(range(1, 8))
P = tuple(tuple((i & j).bit_count() % 2 for j in V) for i in V)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def ids(b):
    while b:
        t = b & -b
        yield t.bit_length()-1
        b ^= t

def mrows(p):
    def rec(k,t,left,sq):
        if k == 7:
            if left == sq == 0:
                yield t
            return
        for a in range(p[k],min(left,6)+1,2):
            if a*a <= sq:
                yield from rec(k+1,t+(a,),left-a,sq-a*a)
    return list(rec(0,(),14,40))
R = [mrows(p) for p in P]
C = {(i,a,j):sum(1<<b for b,y in enumerate(R[j]) if dot(x,y)==26)
     for i,rs in enumerate(R) for a,x in enumerate(rs) for j in range(i+1,7)}
def cliques(rs,compat,t,allowed):
    i=len(t)
    if i==7:
        yield tuple(rs[h][a] for h,a in enumerate(t))
        return
    for a in ids(allowed[i]):
        new=allowed[:]
        for j in range(i+1,7):
            new[j] &= compat[i,a,j]
            if not new[j]:
                break
        else:
            yield from cliques(rs,compat,t+(a,),new)
Ms=set(cliques(R,C,(),[(1<<len(r))-1 for r in R]))

# Simultaneous binary changes of basis on the parity row and column labels.
group=[]
for a,b,c in permutations(V,3):
    f=(a,b,a^b,c,a^c,b^c,a^b^c)
    if not all(f):
        continue
    g=tuple(next(y for y in V if all(((f[i]&y).bit_count()&1)==P[i][j-1] for i in range(7))) for j in V)
    group.append((tuple(x-1 for x in f),tuple(x-1 for x in g)))
assert len(group)==168
reps=[]
while Ms:
    m=min(Ms)
    orb={tuple(tuple(m[i][j] for j in g) for i in f) for f,g in group}
    assert orb<=Ms
    Ms-=orb
    reps.append((m,len(orb)))

def qrows(m):
    def rec(j,t,sq):
        if j==7:
            if sq==0:
                yield t
            return
        for x in range(-m[j],m[j]+1,2):
            if x*x<=sq:
                yield from rec(j+1,t+(x,),sq-x*x)
    return list(rec(0,(),16))

# Remove independent row and column sign changes. At each row, fix its
# first entry in a previously touched column positive, and choose positive
# signs in newly touched columns. Distinct parity rows always overlap.
def allQ(m):
    rs=[qrows(row) for row in m]
    pos=[[sum(1<<a for a,r in enumerate(rr) if r[j]>0) for j in range(7)] for rr in rs]
    neg=[[sum(1<<a for a,r in enumerate(rr) if r[j]<0) for j in range(7)] for rr in rs]
    supports=[[sum(1<<j for j,x in enumerate(r) if x) for r in rr] for rr in rs]
    from functools import lru_cache
    @lru_cache(None)
    def compatible(i,a,j):
        return sum(1<<b for b,y in enumerate(rs[j]) if dot(rs[i][a],y)==0)
    def visit(t,seen,allowed):
        i=len(t)
        if i==7:
            yield tuple(rs[h][a] for h,a in enumerate(t))
            return
        can=allowed[i]
        for j in ids(127^seen):
            can &= ~neg[i][j]
        for a in ids(can):
            s=supports[i][a]
            overlap=seen&s
            if overlap and not ((1<<a)&pos[i][(overlap&-overlap).bit_length()-1]):
                continue
            new=allowed[:]
            for j in range(i+1,7):
                new[j]&=compatible(i,a,j)
                if not new[j]:
                    break
            else:
                yield from visit(t+(a,),seen|s,new)
    yield from visit((),0,[(1<<len(r))-1 for r in rs])

print("M orbit sizes:",[n for m,n in reps],flush=True)
for idx,(m,n) in enumerate(reps):
    hist=Counter()
    first=None
    for q in allQ(m):
        hist[sum(any(abs(x)==3 for x in row) for row in q)]+=1
        if first is None:
            first=q
    print("orbit",idx,"size",n,"sign-normalized Q by number of rows containing 3:",sorted(hist.items()),flush=True)
    if idx==0 and first is not None:
        print("example M,Q:",m,first,flush=True)
```
