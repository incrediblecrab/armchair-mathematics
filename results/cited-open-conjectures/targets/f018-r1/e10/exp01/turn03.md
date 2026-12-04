```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, factorial, perm, prod
from fractions import Fraction
import sympy as sp

# Keep the four crossing powers fixed and balance the multinomial counts
# of 13^(3N) and 57^(4N). Look for a switch that persists as N grows.
seed = ((0,2),(2,4),(0,4),(4,6),(0,6),(6,8))
factors = ((1,3),(3,5),(5,7),(1,7),(3,7),(1,8))
zero = (0,)*6
units = [tuple(int(i==j) for j in range(6)) for i in range(6)]
@cache
def pt(i,j):
    if i>j:
        return pt(j,i)
    if j==i+1 or (i,j)==(0,8):
        return {zero:1}
    if (i,j) in seed:
        return {units[seed.index((i,j))]:1}
    a,b = next((a,b) for a,b in seed if i<a<j<b or a<i<b<j)
    d = units[seed.index((a,b))]
    ans = Counter()
    for c,e in ((a,b),(b,a)):
        for p,m in pt(i,c).items():
            for q,n in pt(j,e).items():
                ans[tuple(x+y-z for x,y,z in zip(p,q,d))] += m*n
    return dict(ans)

B = sp.zeros(6)
for i,j in ((0,1),(1,2),(2,0),(2,3),(3,4),(4,2),(4,5)):
    B[i,j],B[j,i] = 1,-1
Bi = B.inv()
step = (-1,0,0,1,0,1)
assert tuple(B*sp.Matrix(step))==units[1]
H,base = [],[]
for f in factors:
    P = {tuple(map(int,Bi*sp.Matrix(e))):c for e,c in pt(*f).items()}
    low = tuple(map(min,zip(*P)))
    H.append({tuple(a-b for a,b in zip(p,low)):c for p,c in P.items()})
    base.append(tuple(map(int,B*sp.Matrix(low))))
assert set(H[0])=={zero,(1,0,0,0,0,0),(1,1,0,0,0,0)}
assert set(H[2])=={zero,(0,0,0,1,0,0),(0,0,0,1,1,0),(0,0,0,1,1,1)}
assert all(c==1 for P in H for c in P.values())

# Each table retains the 04 allocation on (35,17,37,18).
pool = {(zero,(0,0,0,0)):1}
for j,(i,m) in enumerate(((1,1),(3,3),(4,1),(5,1))):
    for _ in range(m):
        nxt = Counter()
        for (h,s),c in pool.items():
            for p,k in H[i].items():
                v = tuple(a+b for a,b in zip(h,p))
                if v[2]<=3:
                    t = s[:j]+(s[j]+p[2],)+s[j+1:]
                    nxt[v,t] += c*k
        pool = nxt
def cats(x,y,u,v,w):
    return (-x,x-y,y,-u,u-v,v-w,w)
tables = defaultdict(Counter)
for ((x,y,z,u,v,w),s),c in pool.items():
    if z==3:
        tables[s][cats(x,y,u,v,w)] += c
mass = {s:sum(tab.values()) for s,tab in tables.items()}
top = sorted(s for s in mass if mass[s]==max(mass.values()))
print("z=3 allocation masses",sorted(mass.items()),flush=True)
assert len(top)==2
dot = lambda a,b: sum(i*j for i,j in zip(a,b))
st = cats(-1,0,1,0,1)
def moments(tab):
    return ([sum(c*t[j] for t,c in tab.items()) for j in range(7)],
            sum(c*dot(t,t) for t,c in tab.items()))
mom = {s:moments(tables[s]) for s in top}
def score(s,d):
    a,b = mom[s]
    return mass[s]*dot(d,d)-2*dot(d,a)+b

opts = []
for off in product(range(4),range(4),range(3),range(2,7),range(4)):
    d = cats(*off)
    scores = []
    for q in (-1,0,1):
        v = tuple(a+q*b for a,b in zip(d,st))
        scores.append(tuple(score(s,v) for s in top))
    dl,dr = (l-r for l,r in (scores[0],scores[2]))
    if dl*dr<0:
        # Among the strongest asymptotic switches, stay near the means.
        opts.append((max(-abs(dl),-abs(dr)),sum(scores[1]),off,
                     top[int(dl>0)],top[int(dr>0)]))
_,_,off,sl,sr = min(opts)
xo,yo,uo,vo,wo = off
print("powers (3N,1,4N,3,1,1); offsets (x,y,u,v,w)",off,
      "asymptotic unique modes at left/right",sl,sr,flush=True)

# For each entry, the seven factorial arguments are N+delta_j.
# A common denominator across ALL entries/modes gives integer polynomials.
ds = []
for q in (-1,0,1):
    tar = cats(xo-q,yo,uo+q,vo,wo+q)
    ds.append({s:Counter({tuple(a-b for a,b in zip(tar,t)):c for t,c in tab.items()})
               for s,tab in tables.items()})
all_delta = set().union(*(set(tab) for dd in ds for tab in dd.values()))
U = tuple(map(max,zip(*all_delta)))
K = sum(U)
assert all(sum(t)==0 for t in all_delta)
print("common factorial upper offsets",U,"polynomial degree",K,flush=True)
@cache
def values(N):
    f = [{t:perm(N+a,a-t) for t in {d[j] for d in all_delta}}
         for j,a in enumerate(U)]
    mon = {d:prod(f[j][t] for j,t in enumerate(d)) for d in all_delta}
    return [{s:sum(c*mon[d] for d,c in tab.items()) for s,tab in dd.items()} for dd in ds]
@cache
def totals(N):
    return tuple(map(lambda tab:sum(tab.values()),values(N)))
def det(N):
    L,M,R = totals(N)
    return M*M-L*R
def newton(vals):
    out = []
    while vals:
        out.append(vals[0])
        vals = [b-a for a,b in zip(vals,vals[1:])]
    return out
def proves(seq):
    return seq[0]>0 and min(seq)>=0

lo = max(1,-min(U))
for start in (lo,lo+1,lo+2,lo+4,lo+8,lo+16,lo+32,lo+64):
    detdiff = newton([det(n) for n in range(start,start+2*K+1)])
    comparisons = [newton([values(n)[q][s]-values(n)[q][t]
                           for n in range(start,start+K+1)])
                   for q,s in ((0,sl),(2,sr)) for t in tables if t!=s]
    if proves(detdiff) and all(map(proves,comparisons)):
        print("all-integer Newton certificates from N =",start,
              "determinant degree",max(i for i,c in enumerate(detdiff) if c),
              "mode comparisons",len(comparisons),
              "all nonzero forward differences positive:",flush=True)
        for q,s in ((0,sl),(2,sr)):
            t = next(t for t in top if t!=s)
            diff = newton([values(n)[q][s]-values(n)[q][t] for n in range(start,start+K+1)])
            print("  against other tied leading mode, degree / leading Newton coefficient:",
                  max(i for i,c in enumerate(diff) if c),next(c for c in reversed(diff) if c))
        break
else:
    start = None
    print("no all-N Newton certificate in attempted shifts",flush=True)

ac = sum(mass.values())
if start is not None:
    lead = Fraction(detdiff[2*K-1],factorial(2*K-1)*ac**2)
    assert detdiff[2*K]==0 and lead==6
    print("exact limit N*(M^2/(LR)-1) =",lead,flush=True)

for N in sorted({1,2,4,16,64,256}|set(range(lo,start or lo))):
    if N<lo:
        continue
    L,M,R = totals(N)
    norm = Fraction(factorial(3*N)*factorial(4*N),prod(factorial(N+t) for t in U))
    tri = tuple(a*norm for a in (L,M,R))
    assert all(a.denominator==1 for a in tri)
    modes = [sorted(s for s,c in v.items() if c==max(v.values())) for v in values(N)]
    h = (2*N+xo,N+yo,3,3*N+uo,2*N+vo,N+wo)
    powers = (3*N,1,4*N,3,1,1)
    lc = tuple(map(int,B*sp.Matrix(h)+sp.Matrix([sum(n*p[j] for n,p in zip(powers,base))
                                                 for j in range(6)])))
    print("N",N,"Laurent center",lc,"endpoint modes",modes[0],modes[2],
          "triple" if N<=4 else "ratio",
          tuple(map(int,tri)) if N<=4 else Fraction(M*M,L*R),flush=True)
assert all(det(n)>0 for n in range(lo,start or lo))
```
