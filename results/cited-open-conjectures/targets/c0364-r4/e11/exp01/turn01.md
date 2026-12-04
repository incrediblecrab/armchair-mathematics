```python
from itertools import product
from functools import cache

B = ((7,5,4,3,3,3,1,0), (6,6,5,2,2,0,0,0), (12,10,5,5,5,5,3,2))
n = 8

def tableaux(boundary, m):
    lam, mu, nu = [tuple(m*x for x in side) for side in boundary]
    cells = [(j,c) for j in range(n) for c in range(nu[j],lam[j],-1)]
    assert len(cells) == sum(mu)
    grid = [{} for _ in range(n)]
    rows = [[0]*(j+1) for j in range(n)]
    used = [0]*n
    def visit(t):
        if t == len(cells):
            assert tuple(used) == mu
            yield tuple(map(tuple,rows))
            return
        j,c = cells[t]
        lo = grid[j-1].get(c,-1)+1 if j else 0
        hi = min(j,grid[j].get(c+1,j))
        for k in range(lo,hi+1):
            if used[k] == mu[k] or (k and used[k] == used[k-1]):
                continue
            grid[j][c] = k
            rows[j][k] += 1
            used[k] += 1
            yield from visit(t+1)
            used[k] -= 1
            rows[j][k] -= 1
            del grid[j][c]
    yield from visit(0)

def addrow(total, row):
    return tuple(x+y for x,y in zip(total,row+(0,)*(n-len(row))))

# For row j+1: off-diagonal multiplicities, column slacks, ballot slacks.
def rhombi(j, gap, prev, total, row):
    return (row[:j]
            + tuple(gap+sum(prev[:k])-sum(row[:k+1]) for k in range(j))
            + tuple(total[k]-total[k+1]-row[k+1] for k in range(j)))

gaps = (0,) + tuple(B[0][j-1]-B[0][j] for j in range(1,n))
def slacks(a, m):
    total, prev, out = (0,)*n, (), []
    for j,row in enumerate(a):
        out.append(rhombi(j,m*gaps[j],prev,total,row))
        total, prev = addrow(total,row), row
    assert all(v >= 0 for rr in out for v in rr)
    return tuple(out)

S,T = (sorted(tableaux(B,m)) for m in (1,2))
P,Q = [slacks(a,1) for a in S], [slacks(a,2) for a in T]
print("Seed counts:",len(S),len(T))
for i,a in enumerate(S):
    print("X",i,"rows:", "/".join("".join(str(k+1)*v for k,v in enumerate(r)) for r in a))
pair_sums = {tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))
             for i,a in enumerate(S) for b in S[i:]}
assert pair_sums <= set(T)
print("Doubled indices outside pair sums:",[i for i,a in enumerate(T) if a not in pair_sums])

def solve(omit):
    keep = [i for i in range(len(S)) if i != omit]
    cap = [tuple(map(min,zip(*(P[i][j] for i in keep)))) for j in range(n)]
    cuts = [(j,k,P[omit][j][k]+1) for j in range(n) for k,u in enumerate(cap[j])
            if P[omit][j][k] < u]
    bounds = [(j,k,h,sum(q[j][k]>=2*h for q in Q)) for j,k,h in cuts]
    print("Omit",omit,"separating cuts (row, family, index, threshold, double upper bound):",
          [(j+1,"PCW"[k//j],k%j+1,h,count) for j,k,h,count in bounds])
    upper = max((x[-1] for x in bounds),default=-1)

    # Affine shifts set the last lambda and mu parts of G to zero without
    # changing any slack. They are then zero in every residual as well.
    # Both summands have nonnegative row counts and lambda gaps.
    choices = [list(product(*(range(v+1) for v in
                     map(min,zip(*(S[i][j] for i in keep)))))) for j in range(n)]
    @cache
    def rowmask(j,z):
        if any(v<0 or v>u for v,u in zip(z,cap[j])):
            return None
        alive = all(v<=u for v,u in zip(z,P[omit][j]))
        mask = sum(1<<i for i,q in enumerate(Q)
                   if all(2*v<=u for v,u in zip(z,q[j])))
        return alive,mask

    best, witness = -1,None
    seen, path = set(),[]
    def search(j,prev,total,alive,mask):
        nonlocal best,witness
        if best == upper or mask.bit_count() <= best:
            return
        if alive and not any(r>=j for r,k,h in cuts):
            return
        if j == n:
            best,witness = mask.bit_count(),(tuple(path),mask)
            return
        key = (j,prev,total,alive,mask)
        if key in seen:
            return
        seen.add(key)
        for row in choices[j]:
            nxt = addrow(total,row)
            for d in range(gaps[j]+1):
                state = rowmask(j,rhombi(j,d,prev,total,row))
                if state is not None:
                    a,t = state
                    path.append((d,row))
                    search(j+1,row,nxt,alive and a,mask&t)
                    path.pop()
    search(0,(),(0,)*n,True,(1<<len(T))-1)

    if witness is None:
        print("No subtraction keeps exactly the specified triple.")
        return
    path,mask = witness
    d,rows = zip(*path)
    lg = tuple(sum(d[j+1:]) for j in range(n))
    mg = tuple(sum(row[k] for row in rows[k:]) for k in range(n))
    vg = tuple(x+sum(row) for x,row in zip(lg,rows))
    rem = tuple(tuple(x-y for x,y in zip(side,g)) for side,g in zip(B,(lg,mg,vg)))
    assert all(side[-1]>=0 and all(x>=y for x,y in zip(side,side[1:])) for side in rem)
    direct = tuple(sum(1 for _ in tableaux(rem,m)) for m in (1,2))
    assert direct == (3,best)
    print("Exact maximum:",best,"surviving doubled indices:",[i for i in range(len(T)) if mask>>i&1])
    print("Residual:",rem,"direct LR counts:",direct,"G row counts:",rows)

assert (len(S),len(T)) == (4,10)
for omit in range(4):
    solve(omit)
```
