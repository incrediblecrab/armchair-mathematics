```python
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np
from time import monotonic

blue = [[(i-j) % 8 in (0,1,2,6,7) for j in range(8)] for i in range(8)]

def profiles(q):
    B = (5*q+1)//2
    reps = {}
    for h in combinations_with_replacement(range(8), 8*q-3*B):
        s = tuple(h.count(i) for i in range(8))
        if sum(v > 0 for v in s) < 2:
            continue
        if s != min(tuple(s[(a+d*i)%8] for i in range(8))
                    for a in range(8) for d in (-1,1)):
            continue
        x = tuple(3*q-B-s[i]-s[(i+3)%8]-s[(i+6)%8] for i in range(8))
        assert min(x) >= 0 and sum(x) == B
        assert all(q-sum(x[(i+j)%8] for j in range(3)) == s[i] for i in range(8))
        reps[s] = x
    def priority(s):
        return (sum(v*v for v in s),
                max(abs(8*sum(s[(i+j)%8] for j in range(k))-k*sum(s))
                    for i in range(8) for k in range(1,8)), s)
    return [(s,reps[s]) for s in sorted(reps,key=priority)]

def edges(x):
    return sum(v*(v-1)//2 for v in x) + sum(
        x[i]*x[j] for i in range(8) for j in range(i) if blue[i][j])

# If AP_(q+1) is absent, alternately peel smallest row per column,
# largest column per row, for q-1 rounds. Every edge must be peeled.
def cap(n,q):
    return sum(n-h for h in range(1,min(n,q)))

def density_failure(x,q):
    for mask in sorted(range(1,256),key=int.bit_count,reverse=True):
        y = tuple(v if mask>>i & 1 else 0 for i,v in enumerate(x))
        n = sum(y)
        if n>q and edges(y)>cap(n,q):
            return mask,edges(y)-cap(n,q)
    return None

bicliques = []
for m in range(1,256):
    U = [i for i in range(8) if m>>i&1]
    V = [j for j in range(8) if all(blue[i][j] for i in U)]
    if V and U == [i for i in range(8) if all(blue[i][j] for j in V)]:
        bicliques.append((U,V))

def cut_search(x,q):
    # All orders are walks through the prefix-count lattice. Only necessary
    # conditions are imposed; a surviving walk is NOT an avoiding order.
    n,t = sum(x),q//2
    D = cap(n,q)-edges(x)
    shape = np.array(x,dtype=np.int32)+1
    step = np.cumprod([1,*shape[:-1]],dtype=np.int32)
    ids = np.arange(int(np.prod(shape)),dtype=np.int32)
    a = [((ids//step[i])%shape[i]).astype(np.int16) for i in range(8)]
    p = sum(a)
    deg = [sum(a[i] for i in range(8) if blue[i][j]) for j in range(8)]
    total = [int(g[-1]) for g in deg]
    ok = np.ones(len(ids),dtype=bool)
    # Across a cut the blue rectangle cannot contain the left-start
    # path. Peeling its columns t times and rows t-1 times gives this
    # bound whenever the left size >t and the right size >=t.
    cross = sum(a[i]*(total[i]-deg[i]) for i in range(8))
    ok &= ~((p>t)&(n-p>=t)&(cross>t*(n-p)+(t-1)*(p-t)))
    for U,V in bicliques:
        ok &= ~((sum(a[i] for i in U)>t)&
                (sum(x[j]-a[j] for j in V)>=t))
    inf = 30000
    cost = np.full(len(ids),inf,dtype=np.int16)
    cost[0] = 0
    for j in range(1,n+1):
        layer = np.flatnonzero((p==j)&ok)
        # In a full triangular array, column j can be used in at most C
        # column peels, and row j in at most R row peels. Any missing
        # slots must fit in the global deficit D.
        C = min(t,j-1,n-j+1)
        R = min(t-1,j-1,n-j)
        for i in range(8):
            z = layer[a[i][layer]>0]
            prev = z-step[i]
            incoming = deg[i][prev]
            outgoing = total[i]-1-incoming
            loss = np.maximum(0,C-incoming)+np.maximum(0,R-outgoing)
            cost[z] = np.minimum(cost[z], cost[prev]+loss)
        if not len(layer) or np.min(cost[layer])>D:
            return ("EXCLUDED",j,D)
    if cost[-1]>D:
        return ("EXCLUDED",n,D)
    word = []
    z = len(ids)-1
    for j in range(n,0,-1):
        for i in range(8):
            if not a[i][z]:
                continue
            prev = z-step[i]
            v = int(deg[i][prev])
            loss = max(0,min(t,j-1,n-j+1)-v)+max(0,min(t-1,j-1,n-j)-(total[i]-1-v))
            if int(cost[z]) == int(cost[prev])+loss:
                word.append(i)
                z = prev
                break
        else:
            raise AssertionError("traceback")
    w = word[::-1]
    return ("SURVIVES",int(cost[-1]),D,"".join(map(str,w)),score(w))

def score(w):
    n=len(w)
    L=[1]*n
    R=[1]*n
    best=1
    for i in range(n-1,-1,-1):
        L[i]=R[i]=1
        for j in range(i+1,n):
            old=R[j]
            L[j]=max(L[j-1],1+old) if blue[w[i]][w[j]] else L[j-1]
            R[j]=max(old,1+L[j-1]) if blue[w[i]][w[j]] else old
        best=max(best,L[-1])
    return best

start=monotonic()
for q in (6,8,10,12,16):
    cases=profiles(q) if q!=16 else [((1,)*8,(5,)*8)]
    survivors=[]
    failures=Counter()
    for s,x in cases:
        fail=density_failure(x,q)
        if fail:
            failures["full" if fail[0]==255 else "subset"]+=1
        else:
            survivors.append((s,x))
    print("q",q,"profiles",len(cases),"density exclusions",dict(failures),
          "remaining",len(survivors),"most spread",cases[0],flush=True)
    stats=Counter()
    examples=[]
    for s,x in survivors:
        if monotonic()-start>245 and q!=16:
            stats["UNTESTED"]+=1
            continue
        r=cut_search(x,q)
        stats[r[0]]+=1
        if len(examples)<4 or (r[0]=="SURVIVES" and not any(e[2][0]=="SURVIVES" for e in examples)):
            examples.append((s,x,r))
        if r[0]=="SURVIVES" and r[-1]<=q:
            assert len(r[-2])==(5*q+1)//2
            print("HIT",q,s,x,r,flush=True)
            raise SystemExit
    print("cut tests",dict(stats),"examples",examples,"seconds",round(monotonic()-start,2),flush=True)
```
