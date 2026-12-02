```python
import itertools
from time import monotonic
import numpy as np

A = np.arange(3, 33)
B = (3, 4, 5, 6, 8, 10, 12)
INF = 4096
rng = np.random.default_rng(4702)

def digit_batches(k, entries, size=2048):
    place = k ** np.arange(entries)
    for i in range(0, k**entries, size):
        yield (np.arange(i, min(i+size, k**entries))[:, None] // place) % k

def matrices(p):
    r = np.arange(p)
    unit = (r[None, :] - r[:, None] - 1) % p + 1
    def lift(z):
        return np.minimum(INF, unit + p*z.reshape(-1, p, p)).astype(np.int16)
    if p == 2:
        # All independent choices, including disabling any residue pair.
        alphabet = np.array([*range(21), 24, 28, 32, INF])
        for z in digit_batches(len(alphabet), 4):
            yield lift(alphabet[z])
    elif p == 3:
        for z in digit_batches(3, 9):
            for h in (0, 1, 2, 3, 4, 5, 6, 8, 10, 12):
                alphabets = [(h, h+1, INF)]
                if h:
                    alphabets.extend([(0, h, h+1), (0, h, INF)])
                for alphabet in alphabets:
                    yield lift(np.array(alphabet)[z])
    else:
        for h in (1, 2, 3, 4, 5, 6, 8):
            for alphabet in [(0,h,INF), (h-1,h,h+1), (0,h,h+1,INF)]:
                z = rng.choice(alphabet, size=(2048,p,p))
                yield lift(z)

def red_sweep(L, U, b):
    q,p,_ = L.shape
    r = np.arange(p)
    Ns = (A-1)*(2*b-1)//2
    low = np.ones((q,p), dtype=np.int16)
    high = low.copy()
    both = low.copy()
    result = np.ones((len(A),q), dtype=np.int16)
    events = [[] for _ in range(Ns[-1])]
    for j,n in enumerate(Ns):
        for i in range(min(p,n)):
            events[n-1-i].append((j,i))
    for w in range(1,Ns[-1]):
        t = (r+w)%p
        red = (w<L[:,r,t]) | (w>=U[:,r,t])
        x = np.where(red, high[:,t]+1, 0)
        y = np.where(red, low+1, 0)
        np.maximum(low,x,out=low)
        high[:,t] = np.maximum(high[:,t],y)
        np.maximum(both,x,out=both)
        np.maximum(both,y,out=both)
        for j,i in events[w]:
            np.maximum(result[j],both[:,i],out=result[j])
    return result

def verify(L,U,a,b,n):
    p=len(L)
    blue=[[False]*n for _ in range(n)]
    for x,y in itertools.combinations(range(n),2):
        blue[x][y] = L[x%p,y%p] <= y-x < U[x%p,y%p]
    low=[1]*n
    high=[1]*n
    for w in range(1,n):
        for x in range(n-w):
            y=x+w
            if not blue[x][y]:
                u,v=1+high[y],1+low[x]
                low[x]=max(low[x],u)
                high[y]=max(high[y],v)
    cycles=0
    for x in range(n):
        ways=[int(i==x) for i in range(n)]
        for _ in range(b-1):
            ways=[sum(ways[i] for i in range(x,j) if blue[i][j]) for j in range(n)]
        cycles+=sum(ways[j] for j in range(x+1,n) if blue[x][j])
    return max(low+high),cycles

start=monotonic()
for p in (2,3,4,5,7):
    nmat=0
    best=np.full((len(B),len(A)), 32767)
    examples={}
    for L in matrices(p):
        nmat+=len(L)
        U=L
        for ell in range(2,max(B)):
            # Finite positive jumps are congruent to target minus source mod p.
            U=np.minimum(INF,(U[:,:,:,None]+L[:,None,:,:]).min(axis=2))
            b=ell+1
            if b not in B:
                continue
            k=B.index(b)
            out=red_sweep(L,U,b)
            idx=out.argmin(axis=1)
            vals=out[np.arange(len(A)),idx]
            for j in np.flatnonzero(vals<best[k]):
                a=int(A[j])
                if (a,b) in [(9,3),(10,3),(16,3),(20,4),(12,5),(16,8)] or vals[j]<a:
                    i=idx[j]
                    examples[a,b]=(L[i].copy(),U[i].copy())
                if vals[j]<a:
                    n=(a-1)*(2*b-1)//2
                    m,c=verify(*examples[a,b],a,b,n)
                    assert (m,c)==(vals[j],0)
                    print("COUNTEREXAMPLE",a,b,n,"period",p,"L",L[idx[j]].tolist(),
                          "U",U[idx[j]].tolist(),"exact red max",m,"blue cycles",c,flush=True)
                    raise SystemExit
            best[k]=np.minimum(best[k],vals)
    print("p",p,"matrices",nmat,"evaluations",nmat*len(A)*len(B),
          "elapsed",round(monotonic()-start,1),flush=True)
    for k,b in enumerate(B):
        print(" b",b,"exact minima minus a at a=7,9,10,12,16,20,24,32:",
              (best[k]-A)[np.array([7,9,10,12,16,20,24,32])-3].tolist(),flush=True)
    L,U=examples[9,3]
    m,c=verify(L,U,9,3,20)
    assert (m,c)==(best[0,6],0)
    print(" audited a=9,b=3,N=20: L",L.tolist(),"red max",m,"blue triangles",c,flush=True)
```
