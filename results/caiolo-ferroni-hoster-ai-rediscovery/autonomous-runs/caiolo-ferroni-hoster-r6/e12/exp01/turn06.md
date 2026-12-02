```python
from math import comb, factorial
from time import monotonic
import numpy as np

R = 76
targets = {5, 11, 52} | set(range(53, R+1))
W = 64*((((R+2)**4*factorial(R+1)).bit_length()+63)//64)
MASK = (1<<W)-1
B = 27
BASE = 1<<B

def step(st,e):
    if st is None:
        return None
    D,A = st
    if not D:
        k = e+1
        return ([factorial(k)]+[0]*e,[0]*k)
    h = len(D)
    t,p = sum(D)+sum(A),0
    nd,na = [],[]
    for i in range(h+1):
        m = 1 if not e else 2*(h+1-i) if e==1 else 3*(h+1-i)*(h+2-i)
        nd.append(t*m)
        na.append((p*m)<<W)
        if i<h:
            t -= D[i]+A[i]
            p += D[i]
    return (nd+[0]*e,na+[0]*e)

def add(a,b):
    if a is None:
        return b
    if b is None:
        return a
    return tuple([x+y for x,y in zip(v,w)] for v,w in zip(a,b))

def prefixes(st,d):
    D,A = st
    t,p = sum(D)+sum(A),0
    row = []
    for v,w in zip(D,A):
        p += t
        row.append(p)
        t -= v+w
    assert t==0 and p>>((d+1)*W)==0
    assert (row[0]&MASK)>0 and (row[0]>>(d*W))>0
    return row

def sepweights(r):
    h,d = r-2,(r-1)//2
    A,F = [1],[1]+[0]*h
    for m in range(1,h+1):
        A = [(k+1)*(A[k] if k<len(A) else 0)+(m-k)*(A[k-1] if k else 0)
             for k in range(m)]
        for k,v in enumerate(A):
            F[k+1] += comb(h,m)*v
    G = []
    for k in range(h//2+1):
        v = F[k]
        G.append(v*(-1)**k)
        for i in range(h-2*k+1):
            F[k+i] -= v*comb(h-2*k,i)
    assert not any(F)
    deg = len(G)-1
    prec = 2*r+64
    F = [v<<(prec*(deg-i)) for i,v in enumerate(G)]
    def sign(p):
        v = F[-1]
        for c in F[-2::-1]:
            v = v*p+c
        return (v>0)-(v<0)
    for fine in (4,6,9):
        found = []
        prev,sg = 0,1
        for exp in range(-r-6,r+7):
            base = 1<<(prec+exp-fine)
            for k in range(1<<fine,2<<fine):
                p = k*base
                t = sign(p)
                if not t:
                    found.append((p,p,0))
                elif t*sg<0:
                    found.append((prev,p,sg))
                sg,prev = t,p
            if len(found)==deg:
                break
        if len(found)==deg:
            break
    assert len(found)==deg
    weights = []
    precision = W+4*r
    for j,(a,b,sg) in enumerate(found[:d-1],1):
        while b-a>1:
            c = (a+b)//2
            t = sign(c)
            if t==sg:
                a = c
            elif t:
                b = c
            else:
                a = b = c
        weights.append([((a**i if (i+j)%2==0 else -b**i)<<precision)//(1<<(prec*i))
                        for i in range(d+1)])
    return weights

def stats(r):
    n = r+1
    p = [1]+[0]*n
    for k in range(1,n+1):
        for j in range(k,n+1):
            p[j] += p[j-k]
    T = sum(v-2 for v in p[2:])
    mixed = sum(p[q]-2-q//2 for q in range(3,n+1))
    return T,mixed,T*n,T*n*((r-1)//2-1)

weights = {r:sepweights(r) for r in targets}
scales = {}
counts = {r:[0,0,0] for r in targets}
first = {}

def check(r,group,keys,states):
    s,d = r-1,(r-1)//2
    rows = [prefixes(st,d) for st in states]
    n = s+group
    assert all(len(row)==n for row in rows)
    if (r,group) not in scales:
        # At a=1 the batch contains the unrestricted suffix for each kind.
        e = [max(0,max(((row[-1]>>(i*W))&MASK).bit_length() for row in rows)-2*B)
             for i in range(d+1)]
        wm = []
        for vs in weights[r]:
            w = [v<<ei for v,ei in zip(vs,e)]
            f = max(0,max(abs(v).bit_length() for v in w)-2*B)
            wm.append([v>>f for v in w])
        wm = np.array(wm,dtype=np.int64).T.copy()
        scales[r,group] = e,wm>>B,wm&(BASE-1),np.minimum(wm,0).sum(axis=0)>>(2*B)
    e,wh,wl,correction = scales[r,group]
    assert (d+1)*2*(BASE+1)**2 < 2**63
    size = ((d+1)*W)//8
    for offset in range(0,len(rows),12):
        batch = rows[offset:offset+12]
        data = b"".join(t.to_bytes(size,"little") for row in batch for t in row)
        arr = np.frombuffer(data,dtype="<u8").reshape(-1,d+1,W//64)
        C = np.empty((len(batch)*n,d+1),dtype=np.int64)
        for i,ei in enumerate(e):
            w,shift = divmod(ei,64)
            v = arr[:,i,w]>>shift
            if shift and w+1 < W//64:
                v = v|(arr[:,i,w+1]<<(64-shift))
            assert v.max() < (1<<(2*B))
            C[:,i] = v
        ah,al = C>>B,C&(BASE-1)
        V = ah@wh+((al@wh+ah@wl)>>B)+correction
        counts[r][0] += V.size
        for ij,j in np.argwhere(V<=0):
            q,u = divmod(int(ij),n)
            p = batch[q][u]
            cs = [(p>>(i*W))&MASK for i in range(d+1)]
            counts[r][1] += 1
            if sum(v*w for v,w in zip(cs,weights[r][j]))<=0:
                counts[r][2] += 1
                first.setdefault(r,(keys[offset+q],u,int(j)+1))

start = monotonic()
free = [([],[])]
for pos in range(1,R):
    free.append(step(free[-1],0))

# Build sums over upper tails directly. In the two-pair state indexed by b,
# the first doubled position is >=a and the second is >=b. A new second
# double uses precisely the preceding one-double state. No type enumeration
# or assumption about the sign of a single raw shape is needed.
for a in range(1,R):
    one = tri = None
    pairs = {}
    for pos in range(a,R):
        second = step(one,1)
        if pos>a:
            pairs = {b:add(step(pairs.get(b),0),second) for b in range(a+1,pos+1)}
        tri = add(step(tri,0),step(free[pos-1],2))
        one = add(step(one,0),step(free[pos-1],1))
        r = pos+1
        if r not in targets:
            continue
        if a==1:
            check(r,0,["free"],[free[pos]])
        check(r,1,[("double",a)],[one])
        check(r,2,[("triple",a)]+[("pair",a,b) for b in pairs],
              [tri]+list(pairs.values()))
    r = a+1
    if r in targets:
        s,d = r-1,(r-1)//2
        expected = (s + s*(s+1) + s*(s+1)//2*(s+2))*(d-1)
        assert counts[r][0]==expected
        print("r; actual suffix signs across excess 0,1,2; higher-precision checks; "
              "uncertified; first:",r,*counts[r],first.get(r),flush=True)
    if a%20==0:
        print("threshold, elapsed seconds",a,round(monotonic()-start,1),flush=True)

print("cumulative r=5..76 for excess two: types, mixed, prefixes, implied signs:",
      *map(sum,zip(*(stats(r) for r in range(5,R+1)))),flush=True)
```
