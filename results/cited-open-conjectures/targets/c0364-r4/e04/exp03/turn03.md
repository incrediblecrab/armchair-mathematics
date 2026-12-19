```python
from itertools import combinations
from math import comb
from sympy import Matrix

def minimal(drops, s):
    # At t=m=s, C=A+(s,s,s,s,s). Transpose to get the three diagrams.
    d = (5,) + tuple(sorted(drops, reverse=True)) + (0,)
    a = tuple(x for x in d[1:] for _ in range(s))
    c = tuple(x for x in d[:-1] for _ in range(s))
    return a, (4,)*s + (1,)*s, c

def witness(drops, s, j):
    a,b,c = minimal(drops,s)
    grid = {}
    counts = [0]*len(b)
    rows = []
    for i,(l,r) in enumerate(zip(a,c)):
        block,h = divmod(i,s)
        row = [h+1]*(r-l)
        if len(drops)==2:
            if block==1 and h>=s-j:
                row[-1] = h+j+1
            if block==2:
                row[-1] = s-j+h+1 if h<j else s+h+1
        else:
            assert len(drops)==3 and s==1
            if block==j:
                row[-1] = 2
        assert row==sorted(row)
        for col,v in zip(range(r,l,-1),reversed(row)):
            assert grid.get((i-1,col),0)<v
            grid[i,col]=v
            counts[v-1]+=1
            assert all(x>=y for x,y in zip(counts,counts[1:]))
        rows.append(row)
    assert tuple(counts)==b
    if len(drops)==2:
        return [rows[s+h].count(h+1) for h in range(s)]
    return [rows[h].count(2) for h in (1,2)]

for k in (2,3):
    for drops in combinations(range(1,5),k):
        heights = ([2] if drops!=(2,4) else list(range(1,17))) if k==2 else [1]
        certs = []
        for s in heights:
            js = range(s+1) if k==2 else range(1,4)
            pts = [Matrix(witness(drops,s,j)) for j in js]
            det = Matrix.hstack(*(v-u for u,v in zip(pts,pts[1:]))).det()
            assert abs(det)==1
            certs.append((s,len(pts),int(det)))
        print("drops",drops,"(height, witnesses, consecutive-difference determinant)",certs)

# Independently enumerate all tableaux, not just the constructed ones, on a
# small paired grid. Stretch the conjugate of the p-fold horizontal seed by q.
def exact_paired(p,q):
    a,b,c = minimal((2,4),p)
    a,b,c = [tuple(q*v for v in x) for x in (a,b,c)]
    cells = [(i,j) for i in range(len(c)) for j in range(c[i],a[i],-1)]
    grid, used = {}, [0]*len(b)
    def visit(h):
        if h==len(cells):
            return int(tuple(used)==b)
        i,j=cells[h]
        n=0
        for v in range(grid.get((i-1,j),-1)+1,grid.get((i,j+1),len(b)-1)+1):
            if used[v]==b[v] or (v and used[v]==used[v-1]):
                continue
            used[v]+=1
            grid[i,j]=v
            n+=visit(h+1)
            del grid[i,j]
            used[v]-=1
        return n
    return visit(0)

for p in range(1,5):
    vals=[exact_paired(p,q) for q in range(1,5)]
    print("paired t=1, p=",p,"q=1..4:",vals,flush=True)
    assert vals==[comb(p+q,p) for q in range(1,5)]
```
