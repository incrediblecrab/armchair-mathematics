```python
from collections import Counter
from itertools import product

# All variables in this function are scaled before imposing the LR inequalities.
def slices(P, M):
    a,b,h,r,s,t,u = (M*v for v in P)
    q, d, k = r-a-2*h, a+b+3*h-r, s-a
    if q < 0:
        return
    for x in range(max(0,d-a), min(h,d,k)+1):
        for y in range(max(0,k-q-x,t-a-x), min(h,k-x)+1):
            # For fixed x,y, all legal z form one closed integer interval.
            lo = max(0, d-u-y, x-y, u-d+x, t-d-q+k-2*y, b-q-y)
            hi = min(t-d+x, d-y, a+2*x-d, h+x-y)
            if lo <= hi:
                yield x,y,lo,hi

def count(P,M,cap=None):
    n = 0
    for x,y,lo,hi in slices(P,M):
        n += hi-lo+1
        if cap is not None and n >= cap:
            return cap
    return n

# Independent cell-by-cell LR rule. Read right to left, top to bottom;
# impose the ballot inequalities after each letter.
def direct(P,M):
    a,b,h,r,s,t,u = (M*v for v in P)
    inner, outer = (a+2*h,a+h,a,0,0), (r,r,s,t,u)
    target = (b+2*h,b+h,b)
    cells = [(i,j) for i in range(5) for j in range(outer[i],inner[i],-1)]
    grid, used = {}, [0,0,0]
    def visit(p):
        if p == len(cells):
            return int(tuple(used) == target)
        i,j = cells[p]
        n = 0
        for v in range(grid.get((i-1,j),0)+1, grid.get((i,j+1),3)+1):
            if used[v-1] == target[v-1] or (v > 1 and used[v-1] == used[v-2]):
                continue
            grid[i,j] = v
            used[v-1] += 1
            n += visit(p+1)
            used[v-1] -= 1
            del grid[i,j]
        return n
    return visit(0)

def shapes(a,b,h):
    N = 3*(a+b+2*h)
    for r in range(max(a,b)+2*h, min(N//2,a+b+3*h)+1):
        rem = N-2*r
        for s in range(max(a,b,(rem+2)//3), min(r,rem)+1):
            for t in range(min(s,rem-s), (rem-s+1)//2-1,-1):
                yield a,b,h,r,s,t,rem-s-t

control = (1,1,1,4,2,1,1)
print("control F(0..4):", [count(control,m) for m in range(5)])
checks = 0
for a,b,h in product(range(3),range(3),range(3)):
    for P in shapes(a,b,h):
        for m in ((1,2) if a+b+h <= 3 else (1,)):
            f,g = count(P,m),direct(P,m)
            assert f == g, (P,m,f,g)
            checks += 1
print("independent LR checks:",checks,flush=True)

def search():
    tested, hits, examples = Counter(), Counter(), {}
    # c(lambda,mu;nu) is symmetric in lambda,mu, so a<=b suffices.
    for h in range(9):
        for b in range(11):
            for a in range(b+1):
                for P in shapes(a,b,h):
                    t,u = P[-2:]
                    group = "t=u" if t == u else ("t>u>0" if u else "t>u=0")
                    tested[group] += 1
                    if count(P,1,4) != 3:
                        continue
                    pair = count(P,2), count(P,3)
                    key = (group,pair)
                    hits[key] += 1
                    if key not in examples:
                        examples[key] = P
                    if pair not in ((5,7),(6,10)):
                        print("CANDIDATE (a,b,h,r,s,t,u):",P)
                        print("F(0..4):",[count(P,m) for m in range(5)])
                        for m in (1,2,3):
                            print("M, (x,y,zmin,zmax):", m,list(slices(P,m)))
                            print("independent LR count:",direct(P,m),flush=True)
                        return
    print("tested representatives:",sorted(tested.items()))
    for key in sorted(hits):
        P = examples[key]
        print(key,"hits:",hits[key],"example:",P,"M=1 slices:",list(slices(P,1)))
search()
```
