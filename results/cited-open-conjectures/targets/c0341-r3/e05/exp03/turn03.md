```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Measure the actual effect of the four hubs, including below the 7/3 target.
start = monotonic()
caps = [(5,0,1),(5,1,2),(6,2,3),(6,3,4)]
edge = lambda a,b: tuple(sorted((a,b)))
fixed = sorted({edge(a,b) for f in caps for a,b in combinations(f,2)})
free = [(0,4),(0,6),(1,6),(3,5),(4,5)]
edges = free + fixed
adj = [[] for _ in range(7)]
for i,(a,b) in enumerate(edges):
    adj[a].append((b,i)); adj[b].append((a,i))
N = np.array(list(product(range(1,9),repeat=5)),dtype=int)
good = np.ones(len(N),dtype=bool)
tests = set()
def walk(path,es):
    for w,i in adj[path[-1]]:
        if w == path[0] and len(path)>=3 and path[1]<path[-1]:
            c = es+[i]
            tests.add((2*sum(j>=5 for j in c),tuple(sorted(j for j in c if j<5))))
        elif w>path[0] and w not in path:
            walk(path+[w],es+[i])
for v in range(7): walk([v],[])
for c,ii in tests:
    if c+len(ii)<9 and ii:
        L=c+N[:,list(ii)].sum(axis=1)
        good &= (L>=9)|(L%2==0)
profiles = set(map(tuple,N[good].tolist()))
def minimal(x):
    return not any(x[:i]+(a-2,)+x[i+1:] in profiles
                   for i,a in enumerate(x) if a>=3)
mins = sorted(x for x in profiles if minimal(x))
assert (len(profiles),len(mins))==(11551,85)

masks = np.arange(128)
P = np.array([(masks>>v)&1 for v in range(7)])
S = 1-2*P
diff = np.array([P[a]^P[b] for a,b in edges])
C = np.array([1-2*np.prod(1-P[list(f)],axis=0) for f in caps])
# Normalize palette masses by surplus a-2b. Then Sx=1,
# T=sum(x)=a/(a-2b), and chi_f=2T/(T-1) at the maximum T.
# Path rows count parity disagreements. A hub needs at least (T-1)/2
# mass avoiding its triple, equivalently C_j x <= 1.
def integerize(vec):
    f = [Fraction(float(t)).limit_denominator(10**6) for t in vec]
    d = lcm(*(t.denominator for t in f))
    return np.array([int(t*d) for t in f],dtype=object),d
def optimum(A,b):
    res = linprog(-np.ones(128),A_ub=A,b_ub=b,A_eq=S,b_eq=np.ones(7),method="highs")
    assert res.success, res.message
    s,d = integerize(res.x)
    zw,h = integerize(-np.r_[res.eqlin.marginals,res.ineqlin.marginals])
    z,w = zw[:7],zw[7:]
    assert min(s)>=0 and all(S@s==d) and all(A@s<=b.astype(object)*d)
    assert min(w)>=0 and min(z@S+w@A)>=h
    T = Fraction(sum(s),d)
    assert T==Fraction(sum(z)+w@b,h) and T>1
    return 2*T/(T-1),w

def compare(x):
    if all(a%2==0 for a in x):
        # All original terminals lie on one side, all four hubs on the other.
        return Fraction(2),Fraction(2)
    L=np.array(list(x)+[2]*len(fixed))
    D=diff^(L[:,None]%2)
    A=np.vstack((D,C)); b=np.r_[L,[1]*4]
    after,w=optimum(A,b)
    # If hub prices vanish, the same exact dual applies before capping.
    before=after if not any(w[-4:]) else optimum(D,L)[0]
    assert before<=after<=Fraction(7,3)
    return before,after

results={}
for x in mins: results[x]=compare(x)
print("same-parity minima (uncapped chi_f, capped chi_f):",
      sorted((str(a),str(b),n) for (a,b),n in Counter(results.values()).items()),
      flush=True)
print("exact maxima on minima, hence on full family (longer paths add backtracks):",
      tuple(str(max(z[i] for z in results.values())) for i in (0,1)),flush=True)
for x in sorted(profiles-set(mins)):
    if monotonic()-start>245: break
    results[x]=compare(x)
increased=[x for x,(a,b) in results.items() if b>a]
best=max(b for a,b in results.values())
gain=max(b-a for a,b in results.values())
print("profiles exactly priced",len(results),"strict increases",len(increased),
      "largest capped chi_f",best,"largest hub increase",gain)
for desc,xx in [("largest capped ratio",[x for x,(a,b) in results.items() if b==best]),
                ("largest increase",[x for x,(a,b) in results.items() if b-a==gain])]:
    x=min(xx)
    print(desc,"count",len(xx),"example",x,"before/after",*map(str,results[x]))
print("first strictly raised profiles",
      [(x,str(results[x][0]),str(results[x][1])) for x in sorted(increased)[:8]])
```
