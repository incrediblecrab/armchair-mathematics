```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
import random, time
import numpy as np

# Self-contained: do not rely on files surviving between runs.
t0 = time.monotonic()

def fibers(lam, nu, width, mu=None):
    n = len(lam)
    if any(not 0 <= v-l <= width for l,v in zip(lam,nu)):
        return {}
    if mu is not None and sum(nu)-sum(lam) != sum(mu):
        return {}
    L = n-1 if mu is None else sum(u>0 for u in mu)
    cap = 3 if mu is None else 4
    bound = [0]+([width]*L if mu is None else list(mu[:L]))
    stride = [0]+([(width+1)**i for i in range(L)] if mu is None else [0]*L)
    end = n*width
    w = bytearray(end+2)
    w[end+1] = L+1
    cells = []
    heights = [sum(v>=c for v in nu) for c in range(nu[0]+1)]
    for r,(l,v) in enumerate(zip(lam,nu)):
        for t in range(v-l):
            c = v-t
            pos = r*width+t
            up = (r-1)*width+nu[r-1]-c if r and c>lam[r-1] else end
            right = pos-1 if t else end+1
            cells.append((pos,up,right,min(r+1,L-(heights[c]-r-1))))
    counts = [width]+[0]*L
    out = {}
    stopped = False
    def visit(k,key):
        nonlocal stopped
        if k == len(cells):
            s = out.get(key)
            if s is None:
                out[key] = [bytes(w[:end])]
            elif len(s)<cap:
                s.append(bytes(w[:end]) if len(s)+1<cap else None)
                if mu is not None and len(s)==cap:
                    stopped = True
            return
        pos,up,right,hi = cells[k]
        for a in range(w[up]+1,min(hi,w[right])+1):
            if counts[a]<counts[a-1] and counts[a]<bound[a]:
                counts[a] += 1
                w[pos] = a
                visit(k+1,key+stride[a])
                counts[a] -= 1
                if stopped:
                    return
    visit(0,0)
    return out

@lru_cache(None)
def pts(n):
    return tuple((i,j) for i in range(n+1) for j in range(i,n+1))

@lru_cache(None)
def lift_indices(m):
    idx = {p:k for k,p in enumerate(pts(8))}
    out = []
    for I,J in pts(8*m):
        i,s = divmod(I,m)
        j,t = divmod(J,m)
        mid = (i,j+1) if s<=t else (i+1,j)
        vs = [(i,j)]*(m-max(s,t))+[mid]*abs(s-t)+[(i+1,j+1)]*min(s,t)
        out.append([idx[v] for v in vs])
    return np.array(out,np.intp)

@lru_cache(None)
def rhombi(n):
    idx = {p:k for k,p in enumerate(pts(n))}
    edges = defaultdict(list)
    for i,j in pts(n):
        for mid in ((i+1,j),(i,j+1)):
            tri = [(i,j),mid,(i+1,j+1)]
            if all(p in idx for p in tri):
                a,b,c = (idx[p] for p in tri)
                for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
                    edges[tuple(sorted((x,y)))].append(z)
    R = np.array([e+tuple(zs) for e,zs in edges.items() if len(zs)==2]).T
    assert R.shape == (4,3*n*(n-1)//2)
    return R

def slack(H,n):
    a,b,c,d = rhombi(n)
    return H[...,a]+H[...,b]-H[...,c]-H[...,d]

def hive(lam,word,width):
    n = len(lam)
    W = np.frombuffer(word,np.uint8).reshape(n,width)
    E = np.array([np.asarray(lam)+((W>0)&(W<=i)).sum(1) for i in range(n+1)])
    H = np.pad(E.cumsum(1),((0,0),(1,0)))
    return np.array([H[i,j] for i,j in pts(n)],np.int32)

def diffs(rows):
    x,y = (rows[:,k:k+32].reshape(-1,8,4) for k in (24,56))
    u = []
    for a in range(1,7):
        z = (((y>0)&(y<=a)).sum(2)-((x>0)&(x<=a)).sum(2)).cumsum(1)
        u.append(z[:,a:7])
    u = np.concatenate(u,axis=1).astype(np.int8)
    u *= np.sign(u[np.arange(len(u)),(u!=0).argmax(1)])[:,None]
    assert np.all((u==0)|(u==1)) and np.all(u.max(axis=1)==1)
    return u

P = [tuple(reversed(a))+(0,) for a in combinations_with_replacement(range(5),7)]
keypart = {sum(a*5**i for i,a in enumerate(p)):bytes(p) for p in P}
V = sorted({tuple(a+t for a in p) for p in P for t in range(5)})
va = np.asarray(V)
raw = bytearray()
for l in P:
    d = va-np.asarray(l)
    for j in np.flatnonzero(((d>=0)&(d<=4)).all(1)):
        v = V[j]
        for k,ws in fibers(l,v,4).items():
            if len(ws)==2:
                raw.extend(bytes(l)+keypart[k]+bytes(v)+ws[0]+ws[1])
rows = np.frombuffer(raw,np.uint8).reshape(-1,88)
groups = defaultdict(list)
for k in range(0,len(rows),8192):
    for i,d in enumerate(diffs(rows[k:k+8192]),k):
        groups[d.tobytes()].append(i)
print("records, signatures, elapsed:",len(rows),len(groups),round(time.monotonic()-t0),flush=True)

interior = [t for t,(i,j) in enumerate(pts(8)) if 0<i<j<8]
def pattern(s,m):
    U = np.zeros(len(pts(8)),np.int32)
    U[interior] = np.frombuffer(s,np.int8)
    T = U[lift_indices(m)].sum(1,dtype=np.int32)
    return T,np.minimum(np.arange(m+1,dtype=np.int32)[:,None],T)

# For EVERY lower endpoint A with A and A+U hives, L(A) and L(A)+T
# are hives by triangular refinement. This one inequality per fine
# rhombus certifies L(A)+min(k,T) for EVERY such A, without sampling A.
classhist,pairhist = Counter(),Counter()
matched = []
for s,g in groups.items():
    if len(g)<2:
        continue
    matched.append(s)
    sizes = []
    for m in (2,3):
        T,F = pattern(s,m)
        assert np.all(slack(F,8*m) >= np.minimum(0,slack(T,8*m)))
        assert len({v.tobytes() for v in F})==m+1
        assert set(T.tolist())==set(range(m+1))
        sizes.append(len({(v+w).tobytes() for v in F for w in F}))
    classhist[tuple(sizes)]+=1
    pairhist[tuple(sizes)]+=len(g)*(len(g)-1)//2
print("distinct sum counts (m=2,m=3) by signature:",dict(classhist),
      "by distinct unordered pair before base filtering:",dict(pairhist),flush=True)

def parts(rec):
    return tuple(tuple(rec[k:k+8]) for k in (0,8,16))
def conj(p):
    return tuple(sum(a>=j for a in p) for j in range(1,max(p)+1))
def lower(rec):
    return min((hive(tuple(rec[:8]),rec[k:k+32],4) for k in (24,56)),key=tuple)

rng = random.Random(331802)
seen = set()
hist,rankhist = Counter(),Counter()
deadline = min(t0+282,time.monotonic()+70)
for trial in range(100000):
    s = rng.choice(matched)
    i,j = rng.sample(groups[s],2)
    x,y = rows[i].tobytes(),rows[j].tobytes()
    z = tuple(tuple(a+b for a,b in zip(p,q)) for p,q in zip(parts(x),parts(y)))
    B = tuple(map(conj,z))
    if len(B[2])<=8 or B in seen:
        continue
    seen.add(B)
    base = fibers(z[0],z[2],8,z[1]).get(0,[])
    hist[len(base)]+=1
    if len(base)==3:
        rankhist[len(B[2])]+=1
        if sum(rankhist.values())==1:
            print("Representative x,y,B:",parts(x),parts(y),B,
                  "nonzero U at:",[pts(8)[t] for t,v in zip(interior,s) if v],
                  "base words (right-to-left rows, stride 8):",[v.hex() for v in base],flush=True)
            for m in (2,3):
                T,F = pattern(s,m)
                X,Y = (lower(r)[lift_indices(m)].sum(1)+F for r in (x,y))
                assert np.all(slack(X,8*m)>=0) and np.all(slack(Y,8*m)>=0)
                S = {tuple(v+w) for v in X for w in Y}
                # These coordinates, measured from the least sum, distinguish
                # all the distinct full hives; the full arrays are X[p]+Y[q].
                coord = [int(np.flatnonzero(T==h)[0]) for h in range(1,m+1)]
                print("m, reduced sum certificate:",m,
                      sorted({tuple((v+w-X[0]-Y[0])[coord].tolist()) for v in X for w in Y}),
                      "full sum count:",len(S),flush=True)
    if sum(rankhist.values())>=2000 or time.monotonic()>deadline:
        break
print("deduplicated B base counts (4 means >=4):",dict(hist),
      "base-three by conjugate rank:",dict(sorted(rankhist.items())))
```
