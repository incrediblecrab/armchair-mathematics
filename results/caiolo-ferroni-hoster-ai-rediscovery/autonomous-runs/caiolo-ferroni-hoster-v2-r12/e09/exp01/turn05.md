```python
from functools import cache
from math import comb

# Test all ambient dimensions at once: write q^n=q^r w, w=q^(n-r).
# Clear D=prod_{i=1}^{r-1}(q^i-1). Each scaled flag count is polynomial
# in (q,w), of bidegree at most (r(r-1)+d,r-1), including (32q)^k.
S, DEN = 32, 108

@cache
def masks(r):
    full = (1 << (r-1))-1
    d = (r-1)//2
    W = [[0]*(d+1) for _ in range(full+1)]
    for s in range(1 << (r-2)):
        if s & (s << 1):
            continue
        a = full ^ s
        t = a
        while True:
            W[t][s.bit_count()] += (-1)**((a^t).bit_count())
            if not t:
                break
            t = (t-1)&a
    return [(b,(b & -b).bit_length(),b.bit_length(),
             tuple((k,v) for k,v in enumerate(row) if v))
            for b,row in enumerate(W)]

def samples(r,q):
    d = (r-1)//2
    powers = [q**i for i in range(r+1)]
    B = [[1]]
    for j in range(1,r):
        a = B[-1]
        B.append([1]+[a[t-1]+powers[t]*a[t] for t in range(1,j)]+[1])
    K = [[[0]*(d+1) for _ in range(r)] for _ in range(r)]
    inner = [1]*(1 << (r-1))
    for b,t,j,row in masks(r):
        if b:
            prev = b ^ (1 << (j-1))
            inner[b] = B[j][prev.bit_length()]*inner[prev]
        for k,v in row:
            K[t][j][k] += v*inner[b]
    suf = [1]*r
    for j in reversed(range(r-1)):
        suf[j] = suf[j+1]*(powers[j+1]-1)
    scale = [(S*q)**k for k in range(d+1)]
    for w in range(1,r+2):
        N = powers[r]*w
        raw = [[0]*(d+1) for _ in range(r)]
        raw[0] = [v*suf[0] for v in K[0][0]]
        pref = 1
        for j in range(1,r):
            if j>1:
                pref *= powers[r-j+1]*w-1
            base = pref*suf[j]
            normal = (N-1)*base
            for t in range(1,j+1):
                dest = raw[int(t==1)]
                if t>=2:
                    defect = -(q-1)*(powers[r-t]*w-1)*base
                for k,v in enumerate(K[t][j]):
                    dest[k] += v*normal
                    if t>=2:
                        raw[t][k] += v*defect
        yield [a*s for row in raw for a,s in zip(row,scale)]

def diffrows(rows):
    out = []
    while rows:
        out.append(rows[0])
        rows = [[b-a for a,b in zip(u,v)] for u,v in zip(rows,rows[1:])]
    return out

def certificate_rows(r,q0):
    d = (r-1)//2
    D = r*(r-1)+d
    data = [[] for _ in range(r)]
    for q in range(q0,q0+D+2):
        wd = diffrows(list(samples(r,q)))
        assert not any(wd.pop())
        for col,row in zip(data,wd):
            col.append(row)
    result = []
    for z,col in enumerate(data):
        qd = diffrows(col)
        assert not any(qd.pop())
        for j,row in enumerate(qd):
            if any(row):
                result.append((z==0 and j==0,
                               [row[t:t+d+1] for t in range(0,len(row),d+1)]))
    return result

def horner(p,x):
    v = 0
    for a in p:
        v = v*x+a
    return v

def windows(tab,amin,amax):
    out = []
    for a in range(amax+1):
        win = [[amin,DEN],[amin,DEN]]
        for strict,cols in tab:
            if all(l>u for l,u in win):
                break
            b,v,*ds = [horner(col,-a) for col in cols]
            for i,sgn in enumerate((1,-1)):
                l,u = win[i]
                if l>u:
                    continue
                slope = sgn*v
                rhs = int(strict)-DEN*(sgn*b+sum(min(0,sgn*z) for z in ds))
                if slope>0:
                    l = max(l,-((-rhs)//slope))
                elif slope<0:
                    u = min(u,rhs//slope)
                elif rhs>0:
                    l,u = 1,0
                win[i] = [l,u]
        out.append(win)
    return out

def cover(r,W,amin):
    d = (r-1)//2
    def path(l,u):
        # The last sign, (-1)^d at -infinity, is automatic:
        # gamma_0 is the absolute Mobius number of a geometric lattice.
        a = -1
        cuts = []
        for j in range(d):
            while True:
                a += 1
                if a>=len(W):
                    return None
                A,B = W[a][j%2]
                if A<=l and u<=B:
                    break
            cuts.append(a)
        return cuts
    cert = []
    l = amin
    while l<DEN:
        for u in range(DEN,l,-1):
            cuts = path(l,u)
            if cuts is not None:
                cert.append((l,u,cuts))
                l = u
                break
        else:
            cert.append(("gap",l))
            l += 1
    return cert

# First try every graph (p>=1/4, q>=r+1); if that box is too wide,
# try every connected graph (p>=8/27, q>=2r). p=N1/[n choose 1]_q.
for r in (7,9,11):
    for q0,amin in ((r+1,27),(2*r,32),(max(64,2*r),27)):
        W = windows(certificate_rows(r,q0),amin,192)
        cert = cover(r,W,amin)
        missing = [c[1] for c in cert if c[0]=="gap"]
        print("r,q0",r,q0,"density numerator /108 starts at",amin,
              "uncovered unit intervals",missing,
              "certified (l,u,cut numerators at y=-a/(32q))",
              [c for c in cert if c[0]!="gap"],flush=True)
        if not missing:
            break
```
