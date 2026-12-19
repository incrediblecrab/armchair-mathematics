```python
import numpy as np
from collections import defaultdict
from itertools import combinations
from math import comb
from time import monotonic

n = 31
U = (1 << n) - 1
u32 = np.uint32
sh = np.arange(n, dtype=u32)
start = monotonic()

def check_time():
    if monotonic() - start > 265:
        raise TimeoutError

def rot(x, k):
    k %= n
    return ((x << k) & U) | (x >> (n-k))

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def subholes(x):
    h = x
    while True:
        yield h
        if not h:
            return
        h = (h-1) & x

lut = np.zeros((31,4,256), dtype=u32)
for a in range(1,31):
    for j in range(4):
        for v in range(1,256):
            b = v & -v
            lut[a,j,v] = int(lut[a,j,v^b]) | (1 << (a*(8*j+b.bit_length()-1)%31))

def image(x, a):
    t = lut[a]
    return (t[0,x & 255] | t[1,(x >> 8) & 255] |
            t[2,(x >> 16) & 255] | t[3,x >> 24])

def half_groups(offset, length):
    g = defaultdict(list)
    for x in range(1 << length):
        g[x.bit_count(),sum(bits(x << offset)) % n].append(x << offset)
    return {k:np.asarray(v,dtype=u32) for k,v in g.items()}

lo, hi = half_groups(0,15), half_groups(15,16)
orders = [next(k for k in range(1,31) if pow(a,k,31)==1) for a in range(2,31)]

def reps(d):
    # Every translation orbit has one zero-sum member. Enumerate these
    # directly, retaining exactly the minimum under multiplication by units.
    chunks, out, size = [], [], 0
    def flush():
        x = np.concatenate(chunks)
        for a in range(2,31):
            x = x[x <= image(x,a)]
            if not len(x):
                break
        out.append(x)
        chunks.clear()
    for (w,s), L in lo.items():
        H = hi.get((d-w,(-s)%31))
        if H is not None:
            v = (L[:,None] | H).ravel()
            chunks.append(v)
            size += len(v)
            if size >= 65536:
                flush()
                size = 0
    if chunks:
        flush()
    ans = np.sort(np.concatenate(out))
    fixed = comb(n,d)//n
    for o in orders:
        fixed += sum(comb(30//o,(d-i)//o) for i in (0,1)
                     if d>=i and (d-i)%o==0 and (d-i)//o<=30//o)
    assert 30*len(ans) == fixed and np.all(ans[:-1] < ans[1:])
    # Get a useful certified running raw maximum early.
    interval = rot((1 << d)-1, -sum(range(d))*pow(d,-1,n))
    rep = min(int(image(np.array([interval],dtype=u32),a)[0]) for a in range(1,31))
    j = np.searchsorted(ans,rep)
    assert ans[j]==rep
    ans[0],ans[j] = ans[j],ans[0]
    return ans

trip = []
for a,b in combinations(range(1,n),2):
    t = 1 | (1 << a) | (1 << b)
    if t == min(t,rot(t,-a),rot(t,-b)):
        trip.append((a,b,t))
assert len(trip)==145
aa,bb,tt = (np.array(v,dtype=u32) for v in zip(*trip))
dist = lambda v: np.minimum(v,31-v)
da,db,dc = dist(aa),dist(bb),dist(bb-aa)
cols = [np.flatnonzero((da==i)|(db==i)|(dc==i)) for i in range(1,16)]
pc8 = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
def pop(x):
    return sum(pc8[(x >> j) & 255] for j in (0,8,16,24))

C = np.array([[comb(i,j) if j<=i else 0 for j in range(32)]
              for i in range(32)],dtype=np.int64)

def screen(ds,d):
    R = ((ds[:,None] << sh) & u32(U)) | (ds[:,None] >> (31-sh))
    neg = image(ds,30)[:,None]
    point = ((neg << sh) & u32(U)) | (neg >> (31-sh))
    core = ds[:,None] & R[:,aa] & R[:,bb]
    rows = np.arange(len(ds))[:,None]
    closure = np.full(core.shape,U,dtype=u32)
    tab = np.empty((len(ds),256),dtype=u32)
    for k in range(4):
        tab[:,0] = U
        for j in range(min(8,31-8*k)):
            s = 1 << j
            np.bitwise_and(tab[:,:s],point[:,8*k+j,None],out=tab[:,s:2*s])
        closure &= tab[rows,(core >> (8*k)) & 255]
    closed = closure == tt
    c = pop(core)
    p = pop(ds[:,None] & R[:,1:])

    def hist(z):
        return np.bincount((rows*(d+1)+z).ravel(),
                           minlength=len(ds)*(d+1)).reshape(len(ds),d+1)

    # Among j-point holes in D, an eligible hole occurs in >=2 pair
    # intersections and >=1 triple intersection anchored at shift zero.
    # Each translation orbit of triples gives three triples through zero.
    cj = C[:d+1,:d+1]
    Aj = np.minimum(C[d,:d+1],np.minimum((hist(p) @ cj)//2,3*(hist(c) @ cj)))
    Aupper = Aj.sum(axis=1)
    # P_i counts eligible holes in D intersect (D+i). All subholes
    # of any triple core using that pair count towards P_i.
    Plower = np.zeros((len(ds),16),dtype=np.int64)
    for i,js in enumerate(cols,1):
        Plower[:,i] = 1 << c[:,js].max(axis=1).astype(np.int64)
    coremass = np.left_shift(np.int64(1),c.astype(np.int64))
    upper = 3*Aupper[:,None]-Plower[:,da]-Plower[:,db]-Plower[:,dc]+coremass
    return closed,upper,coremass,point

def exact_local(D,point):
    v = np.array([U],dtype=u32)
    for p in bits(D):
        y = v & point[p]
        v = np.concatenate((v,y[pop(y)>=3]))
    m,w = np.unique(v,return_counts=True)
    P = np.array([sum(w[(m & u32(1 << i))!=0].tolist()) for i in range(16)],
                 dtype=np.int64)
    return len(v),P,dict(zip(map(int,m),map(int,w)))

def optimize(W,T):
    m = sorted(W)
    w = [W[x] for x in m]
    V = (1 << len(m))-1
    singles = [i for i,x in enumerate(m) if (x&T).bit_count()==1]
    adj = [0]*len(m)
    for i in singles:
        check_time()
        for j,y in enumerate(m):
            if not m[i]&y:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    mass = lambda S: sum(w[i] for i in bits(S))
    initial = [V ^ sum(1 << i for i in singles)]
    initial += [sum(1 << i for i,x in enumerate(m) if x & (1 << t)) for t in bits(T)]
    best,choice = max((mass(S),S) for S in initial)
    order = sorted(singles,key=lambda i:(-adj[i].bit_count(),-w[i],i))
    stack = [(V,sum(w))]
    nodes = 0
    while stack:
        S,value = stack.pop()
        nodes += 1
        if not nodes%256:
            check_time()
        if value<=best:
            continue
        free,ub,pivot,degree = S,value,-1,0
        for i in order:
            if not (S >> i)&1:
                continue
            nb = adj[i]&S
            deg = nb.bit_count()
            if deg>degree:
                pivot,degree = i,deg
            if ((free >> i)&1) and nb&free:
                z = nb&free
                jbit = z&-z
                free ^= (1 << i)|jbit
                ub -= min(w[i],w[jbit.bit_length()-1])
                if ub<=best:
                    break
        if ub<=best:
            continue
        if pivot<0:
            best,choice = value,S
            continue
        nb = adj[pivot]&S
        cost = mass(nb)
        stack.append((S^nb,value-cost))
        if cost>w[pivot]:
            stack.append((S^(1 << pivot),value-w[pivot]))
    sel = [m[i] for i in bits(choice)]
    assert T in sel and sum(W[x] for x in sel)==best
    assert all(x&y for x,y in combinations(sel,2))
    return best,sel,nodes

def verify(D,T,sel,expected):
    R = [rot(D,i) for i in range(n)]
    wanted = set(sel)
    maxima = {}
    count = 0
    # Enumerate each hole from its first anchor witness, independently
    # recomputing its full mask by containment in the 31 translates.
    prior = []
    for t in bits(T):
        for h in subholes(R[t]):
            if any(not h & ~r for r in prior):
                continue
            m = sum(1 << i for i,r in enumerate(R) if not h & ~r)
            if m in wanted:
                count += 1
                maxima[m] = maxima.get(m,0)|h
        prior.append(R[t])
    assert count==expected>1 << D.bit_count() and maxima.keys()==wanted
    # Testing the unions of whole classes certifies every pair of holes.
    for h in maxima.values():
        for k in maxima.values():
            assert any(not (h|k) & ~r for r in R)
    print("VERIFIED EXCESS",list(bits(D)),list(bits(T)),sel,count,flush=True)

for d in range(9,24):
    threshold = 1 << d
    closed_count = exact_D = solved = nodes = done = 0
    rawpeak = (0,None,None)
    optpeak = None
    active = None
    try:
        ds = reps(d)
        for k in range(0,len(ds),384):
            check_time()
            batch = ds[k:k+384]
            closed,upper,coremass,point = screen(batch,d)
            for i,D0 in enumerate(batch):
                D = int(D0)
                c = closed[i]
                active = (D,None)
                if np.any(c & (upper[i]>min(rawpeak[0],threshold))):
                    check_time()
                    A,P,E = exact_local(D,point[i])
                    exact_D += 1
                    raw = 3*A-P[da]-P[db]-P[dc]+coremass[i]
                    assert np.all(raw[c]<=upper[i,c])
                    peakcol = int(np.argmax(np.where(c,raw,-1)))
                    if raw[peakcol]>rawpeak[0]:
                        rawpeak = (int(raw[peakcol]),D,int(tt[peakcol]))
                    for j in np.flatnonzero(c & (raw>threshold)):
                        a,b,T = trip[j]
                        active = (D,T)
                        assert T in E
                        W = {rot(x,t):w for t in (0,a,b) for x,w in E.items()}
                        assert sum(W.values())==raw[j]
                        if solved<3:
                            print("OPT input d,D,T,raw,classes",d,D,T,int(raw[j]),len(W),flush=True)
                        opt,sel,v = optimize(W,T)
                        solved += 1
                        nodes += v
                        if optpeak is None or opt>optpeak[0]:
                            optpeak = (opt,int(raw[j]),D,T)
                        if opt>threshold:
                            verify(D,T,sel,opt)
                            raise SystemExit
                closed_count += int(c.sum())
                done += 1
        status = "COMPLETE"
    except TimeoutError:
        status = "PARTIAL"
    print(status,"d",d,"reps finished",done,"closed in finished reps",closed_count,
          "exact-local reps",exact_D,"raw>threshold solved",solved,"nodes",nodes,
          "rawpeak(mass,D,T)",rawpeak,"optpeak(opt,raw,D,T)",optpeak,
          "active",active,"seconds",round(monotonic()-start,1),flush=True)
    if status=="PARTIAL":
        break
```
