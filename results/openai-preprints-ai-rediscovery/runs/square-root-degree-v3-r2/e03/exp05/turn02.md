```python
import pickle, math, itertools, heapq
from collections import defaultdict, Counter
from scipy.optimize import brentq

with open("two_gate_bias_catalog.pkl","rb") as f:
    cat, passers = pickle.load(f)

def trim(a):
    a = list(a)
    while a and not a[-1]: a.pop()
    return tuple(a)

def flip(a):
    return (1-a[0],) + tuple(-v for v in a[1:])

# Output complementation of h and input complementation of g preserve a cycle.
byH, byG = defaultdict(list), defaultdict(list)
for k in passers:
    if k[1][0] == 0: byH[trim(k[1])].append(k)
for k in cat: byG[trim(k[1])].append(k)

def compose(g,h):
    a = []
    for c in reversed(g):
        b = [0]*max(1,len(a)+len(h)-1)
        for i,v in enumerate(a):
            for j,w in enumerate(h): b[i+j] += v*w
        b[0] += c
        a = list(trim(b))
    while len(a)<2: a.append(0)
    a[1] -= 1
    return trim(a)

def ev(a,x):
    r = 0.
    for v in reversed(a): r = r*x+v
    return r

def L(k,x):
    return sum(abs(ev(c,x)) for c in k[2])

C = [[math.comb(n,i) for i in range(n+1)] for n in range(26)]
F = [math.factorial(n) for n in range(26)]
clusters = []
def getroots(a):
    n = len(a)-1
    # Common integer scaling of Bernstein coefficients on [0,1/2].
    u = [v*F[j]*F[n-j]*(1<<(n-j)) for j,v in enumerate(a)]
    b = [sum(C[i][j]*u[j] for j in range(i+1)) for i in range(n+1)]
    roots = [.5] if b[-1]==0 else []
    def walk(b,lo,hi,depth):
        s = [1 if v>0 else -1 for v in b if v]
        changes = sum(v!=w for v,w in zip(s,s[1:]))
        if not changes: return
        if changes==1:
            scale = max(map(abs,b))
            co = [C[n][i]*(v/scale) for i,v in enumerate(b)]
            def val(t):
                if t==0: return s[0]
                if t==1: return s[-1]
                return sum(v*t**i*(1-t)**(n-i) for i,v in enumerate(co))
            t = brentq(val,0.,1.,xtol=1e-15)
            roots.append(lo+(hi-lo)*t)
            return
        if depth==38:
            clusters.append((a,lo,hi,changes))
            roots.append((lo+hi)/2)
            return
        left,right = [],[]
        row = b
        while row:
            shift = len(row)-1
            left.append(row[0]<<shift)
            right.append(row[-1]<<shift)
            row = [v+w for v,w in zip(row,row[1:])]
        mid = (lo+hi)/2
        if not left[-1]: roots.append(mid)
        walk(left,lo,mid,depth+1)
        walk(right[::-1],mid,hi,depth+1)
    walk(b,0.,.5,0)
    return roots

rootsdb = {}
ident = []
best = []
nqual = nwins = 0
for h,ks in byH.items():
    for g,js in byG.items():
        a = compose(g,h)
        if not a:
            ident.append((h,g))
            continue
        roots = getroots(a)
        if roots: rootsdb[h,g] = roots
        for p in roots:
            q = ev(h,p)
            if not (0<p<1 and 0<q<1): continue
            opts = [(L(k,p)**2/k[0],k) for k in ks]
            hh,k = max(opts)
            Rh = hh*p*(1-p)/(q*(1-q))
            if Rh < 1-1e-9: continue
            gg,j = max((L(j,q)**2/j[0],j) for j in js)
            gain = hh*gg
            nqual += 1
            nwins += gain>1+1e-9
            entry = (gain,p,q,Rh,cat[k],cat[j],h,g)
            heapq.heappush(best,entry)
            if len(best)>12: heapq.heappop(best)
print("diagonal counts",len(byH),len(byG),"identity pairs",ident)
print("pairs with roots",len(rootsdb),"unresolved root clusters",len(clusters))
print("root cases passing first filter",nqual,"strict cycle wins",nwins)
for item in sorted(best,reverse=True): print(item)
with open("two_gate_roots.pkl","wb") as f: pickle.dump((rootsdb,clusters,ident),f)
```
