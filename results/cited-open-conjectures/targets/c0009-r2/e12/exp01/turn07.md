```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Batch-prune seven-remainder reconstructions at e=190. Rather than fix the
# isomorphism type of T, keep its seven vertices symbolic in the actual order.
# Branch on the position of the 13-end of the anchor; a selector chooses its
# blue 12-neighbor. Neighborhoods of these two vertices are disjoint.
# Omitting saturation initially is a relaxation, so UNSAT covers every
# saturated reconstruction. Restore the exact saturation constraints lazily.
n, cap = 32, 13
t0 = monotonic()

class Formula:
    def __init__(self):
        self.top = 1
        self.cl = [[1]]
    def var(self):
        self.top += 1
        return self.top
    def add(self, *ls):
        s = set(ls)
        if 1 not in s and not any(-l in s for l in s):
            self.cl.append(sorted(s - {-1}))
    def both(self, a, b):
        if a == -1 or b == -1: return -1
        if a == 1: return b
        if b == 1 or a == b: return a
        z = self.var()
        self.add(-z, a); self.add(-z, b); self.add(z, -a, -b)
        return z

c = Formula()
E = [[-1]*n for _ in range(n)]
for i,j in combinations(range(n),2):
    E[i][j] = E[j][i] = c.var()
for i,j,k in combinations(range(n),3):
    c.add(-E[i][j], -E[j][k], -E[i][k])

def unary_count(xs):
    if len(xs)==1: return [1,xs[0]]
    m=len(xs)//2
    A=unary_count(xs[:m]); B=unary_count(xs[m:])
    M=min(14,len(xs))
    V=[1]+[c.var() for _ in range(M)]
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            if 0<i+j<=M: c.add(-a,-b,V[i+j])
            if i+j+1<=M:
                an=A[i+1] if i+1<len(A) else -1
                bn=B[j+1] if j+1<len(B) else -1
                c.add(an,bn,-V[i+j+1])
    return V

D=[unary_count([E[i][j] for j in range(n) if j!=i]) for i in range(n)]
for d in D: c.add(-d[14])
for i,j in combinations(range(n),2): c.add(-D[i][13],-D[j][13],-E[i][j])
# Up to reversal there is a (13,12) anchor with its 13-end in [0,15].
A=[c.var() for _ in range(16)]
for i,a in enumerate(A):
    c.add(-a,D[i][13])
    c.add(-a,*(c.both(E[i][j],D[j][12]) for j in range(n) if j!=i))
c.add(*A)

L={}; R={}
def at(row,k):
    return 1 if k<=1 else row[k] if k<len(row) else -1
def update(v,old,opp,blue):
    # v <=> old OR (red AND opp)
    c.add(-old,v); c.add(blue,-opp,v)
    c.add(-v,old,-blue); c.add(-v,old,opp)

for d in range(n):
    for i in range(n-d):
        j=i+d
        l=[1,1]+[c.var() for k in range(2,min(cap,d+1)+1)]
        r=[1,1]+[c.var() for k in range(2,min(cap,d+1)+1)]
        L[i,j]=l; R[i,j]=r
        if not d: continue
        x=R[i,j-1]; y=L[i+1,j]; b=E[i][j]
        for k in range(2,min(cap+1,d+1)+1):
            update(at(l,k),at(y,k),at(x,k-1),b)
            update(at(r,k),at(x,k),at(y,k-1),b)
            if k<=cap:
                c.add(-at(l,k),at(l,k-1)); c.add(-at(r,k),at(r,k-1))
            # Zero local excess at e=190.
            c.add(b,-at(x,k),at(y,k-1)); c.add(b,-at(y,k),at(x,k-1))
        if i==0: c.add(at(l,min(cap,j+1)))
        if j==n-1: c.add(at(r,min(cap,n-i)))

# Expose the forced colors in the full-rank short boundary intervals.
for k in range(2,14):
    for rev in (False,True):
        path=[k-1-v//2 if v%2==0 else v//2 for v in range(k)]
        if rev: path=[31-x for x in path]
        for x,y in zip(path,path[1:]): c.add(-E[x][y])

def certify(B):
    def blue(i,j): return B[i]>>j&1
    ell=[[1]*n for _ in range(n)]; rho=[[1]*n for _ in range(n)]
    excess=0
    for d in range(1,n):
        for i in range(n-d):
            j=i+d; x=rho[i][j-1]; y=ell[i+1][j]
            if blue(i,j): ell[i][j],rho[i][j]=y,x
            else:
                ell[i][j],rho[i][j]=max(y,x+1),max(x,y+1)
                excess+=max(0,abs(x-y)-1)
    deficit=sum(min(j+1,13)-ell[0][j]+min(n-j,13)-rho[j][31] for j in range(n))
    mask=sum(blue(i,j)<<k for k,(i,j) in enumerate(combinations(range(n),2)))
    tri=sum(blue(i,j)*blue(j,k)*blue(i,k) for i,j,k in combinations(range(n),3))
    ranks=max(map(max,ell)),max(map(max,rho))
    assert mask.bit_count()==190 and deficit==excess==tri==0 and max(ranks)<=13
    return hex(mask),ranks,tri

print("seven-remainder e=190 symbolic reconstruction:",c.top,"variables",len(c.cl),"clauses",flush=True)
done=[]; slices=Counter(); learned_sat=set()
active=list(range(16))
with Solver(name="cadical195",bootstrap_with=c.cl) as sol:
    while active and monotonic()-t0<245:
        nxt=[]
        for i in active:
            if monotonic()-t0>=245:
                nxt.append(i);continue
            sol.conf_budget(3500)
            res=sol.solve_limited(assumptions=[A[i]])
            slices[i]+=1
            if res is False:
                done.append(i)
                print("exhausted position",i,"slices",slices[i],"elapsed",round(monotonic()-t0,1),flush=True)
                continue
            if res is True:
                m=set(sol.get_model())
                B=[sum(1<<j for j in range(n) if E[x][j] in m) for x in range(n)]
                deg=[r.bit_count() for r in B]
                anchor=next(j for j in range(n) if B[i]>>j&1 and deg[j]==12)
                T=[v for v in range(n) if not ((B[i]|B[anchor])>>v&1)]
                assert deg[i]==13 and len(T)==7
                cert=certify(B)
                missing=[(x,y) for x,y in combinations(range(n),2)
                         if not (B[x]>>y&1) and not B[x]&B[y]]
                print("COUNTEREXAMPLE even before saturation: anchor",i,anchor,"T",T,
                      "ordered blue mask, red ranks, triangle count",cert,
                      "unsaturated pairs",len(missing),flush=True)
                if not missing:
                    active=[];nxt=[];break
                for x,y in missing:
                    assert (x,y) not in learned_sat
                    learned_sat.add((x,y)); before=len(c.cl)
                    c.add(E[x][y],*(c.both(E[x][k],E[y][k]) for k in range(n) if k not in (x,y)))
                    for clause in c.cl[before:]: sol.add_clause(clause)
            nxt.append(i)
        active=nxt
        if active:
            print("remaining anchor positions",active,"completed conflict slices",sum(slices.values()),
                  "elapsed",round(monotonic()-t0,1),flush=True)
    print("e=190 exhausted positions",sorted(done),"unresolved",active,
          "solver totals",sol.accum_stats(),flush=True)
print("This batch does not test seven-remainder e>190.")
```
