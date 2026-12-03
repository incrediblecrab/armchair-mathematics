```python
from collections import Counter, defaultdict
from itertools import groupby
import numpy as np

# (a,b,i) means t_(a*omega1^vee+b*omega2^vee) times finite matrix M[i].
# Matrices are row-major and act on columns of fundamental coweight coordinates.
R = [(1,0),(0,1),(1,1),(2,1),(3,1),(3,2)]
def coroot(p,q):
    d = p*p - 3*p*q + 3*q*q
    assert (2*p-3*q)%d == (-3*p+6*q)%d == 0
    return ((2*p-3*q)//d, (-3*p+6*q)//d)
H = [coroot(*r) for r in R]
S = [(1-h*p,-h*q,-k*p,1-k*q) for (p,q),(h,k) in zip(R,H)]
I = (1,0,0,1)
w0 = (-1,0,0,-1)
def mul(A,B):
    a,b,c,d = A
    e,f,g,h = B
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
M = [I]
for A in M:
    for B in S[:2]:
        C = mul(A,B)
        if C not in M:
            M.append(C)
assert len(M) == 12
left = [[M.index(mul(B,A)) for A in M] for B in S]
inv = []
for a,b,c,d in M:
    row = []
    for p,q in R:
        u,v = p*a+q*c, p*b+q*d
        assert (u,v) in R or (-u,-v) in R
        row.append(int((-u,-v) in R))
    inv.append(row)

def length(x):
    a,b,i = x
    return sum(abs(p*a+q*b-neg) for (p,q),neg in zip(R,inv[i]))

def evalword(word):
    a,b = 0,0
    A = I
    for s in word:
        if s == '0':
            h,k = H[-1]
            a,b = a+A[0]*h+A[1]*k, b+A[2]*h+A[3]*k
            A = mul(A,S[-1])
        else:
            A = mul(A,S[int(s)-1])
    return a,b,M.index(A)

rmat = np.array(R, dtype=np.int64)
hs = np.array(H, dtype=np.int64)
lm = np.array(left, dtype=np.int64)
off = np.array(inv, dtype=np.int64)
j = np.tile(np.arange(-6,7,dtype=np.int64),2)
branch = np.repeat(np.array([0,1],dtype=np.int64),13)

def lower_covers(level, target):
    # For a cover |Delta F| <= 1+12, so min(|k|,|k-<alpha,eta>|) <= 6.
    V = np.array(level,dtype=np.int64)
    pair = V[:,:2] @ rmat.T
    m = j[None,None,:] - pair[:,:,None]*branch[None,None,:]
    a = V[:,0,None,None] + m*hs[None,:,0,None]
    b = V[:,1,None,None] + m*hs[None,:,1,None]
    t = lm[:,V[:,2]].T
    neg = off[t]
    L = (abs(a-neg[:,:,0,None]) + abs(b-neg[:,:,1,None])
         + abs(a+b-neg[:,:,2,None]) + abs(2*a+b-neg[:,:,3,None])
         + abs(3*a+b-neg[:,:,4,None]) + abs(3*a+2*b-neg[:,:,5,None]))
    ii,rr,jj = np.nonzero(L == target)
    return sorted(set(zip(a[ii,rr,jj].tolist(), b[ii,rr,jj].tolist(),
                          t[ii,rr].tolist())))

def scan(n,trim):
    v = S[1] if trim == 1 else mul(S[0],S[1])
    w = (-n-1,1,M.index(mul(mul(S[1],w0),v)))
    L = length(w)
    assert L == 10*n+11-trim
    levels = [[w]]
    for c in range(1,7):
        levels.append(lower_covers(levels[-1], L-c))
    # For specified finite reflection s_alpha, two translations match an affine
    # reflection iff they differ by an integer multiple of alpha^vee. Each H
    # is primitive, so equality of det(H,eta) suffices, even for long edges.
    buckets = defaultdict(list)
    dep,up,q,E,above = {},{},{},{},{}
    for c,V in enumerate(levels):
        for x in V:
            a,b,i = x
            dep[x] = c
            up[x] = [y for r,(h,k) in enumerate(H)
                     for y in buckets.get((r,left[r][i],h*b-k*a),())]
            assert len(up[x]) == len(set(up[x]))
            q[x] = len(up[x])-c
            assert q[x] >= 0
            E[x] = sum(q[y] for y in up[x])
            above[x] = x if q[x] else next(
                (above[y] for y in up[x] if dep[y]==c-1 and above[y] is not None),
                None)
        for x in V:
            a,b,i = x
            for r,(h,k) in enumerate(H):
                buckets[r,i,h*b-k*a].append(x)

    if n==1 and trim==1:
        logw = evalword("12120121201212012121")
        logx = evalword("20120121201212")
        print("logged control: top matches", logw==w, "x", logx,
              "(colength, degree, upward degrees)",
              (dep[logx], L+q[logx], sorted(L+q[y] for y in up[logx]))
              if logx in dep else "not in cap", flush=True)

    def cert(x):
        z = above[x]
        path = [x]
        while path[-1] != z:
            p = path[-1]
            path.append(next(y for y in up[p] if dep[y]==dep[p]-1 and above[y]==z))
        return dict(n=n,trim=trim,w=w,L=L,x=x,dx=L+q[x],z=z,dz=L+q[z],
                    cover_path=path,
                    upward=sorted((y,dep[y],L+q[y]) for y in up[x]))

    summary = []
    for c in (5,6):
        V = levels[c]
        interesting = [x for x in V if q[x]==0 and above[x] is not None]
        bad = [x for x in interesting if E[x]==0]
        if bad:
            print("COUNTEREXAMPLE",cert(bad[0]),flush=True)
        if n in (1,400) and interesting:
            x = min(interesting,key=lambda p:(E[p],p))
            print("near/candidate",cert(x),flush=True)
        # q histogram gives every degree intercept: d-10n = 11-trim+q.
        # For zeros below a positive, count by (#positive neighbors,E).
        summary.append((c,tuple(sorted(Counter(q[x] for x in V).items())),
                        tuple(sorted(Counter((sum(q[y]>0 for y in up[x]), E[x])
                                             for x in interesting).items())),
                        len(bad)))
    return tuple(summary)

print("finite matrix indices",dict(enumerate(M)),flush=True)
for trim in (1,2):
    rows = []
    for n in range(1,401):
        rows.append((n,scan(n,trim)))
    for profile,g in groupby(rows,key=lambda a:a[1]):
        ns = [n for n,_ in g]
        print("trim",trim,"n",ns[0],ns[-1],
              "(colength, q histogram, (#positive neighbors,E) histogram among zeros below positive, failures)",
              profile,flush=True)
```
