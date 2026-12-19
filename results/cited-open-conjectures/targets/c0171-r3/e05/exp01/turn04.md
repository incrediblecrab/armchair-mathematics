```python
from functools import lru_cache
from hashlib import sha256
import numpy as np

# Second implementation: infer every boundary rule from the actual position
# and radius, without layer tags. Compare to the exported table fingerprints
# from turn 3. Test the first/last possible uses of each long-window table.
S, SCALE, INF = 1000, 6000, 3073
BANDS = [(i, i) for i in range(2, 11)] + [
    (11, 16), (17, 32), (33, 64), (65, 128), (129, 256),
    (257, 512), (513, 1024), (1025, INF+1)]
expected = {
    1: "34832c6917cf4aa375ab e1f2f2c4f4bdb1a4b4de db370fe7e665095e959d 5a0623d290682aa979ba 120ac6c862e6ecfeab57 435528099746ad2debaa 67b8746a107a87e33c5b",
    2: "0770cfbf4d648764fea8 0e97088f0d510997b11a b65771eff6769bd6fe90 1cc6c3fc34a5eabb1dd3 c93f77b6e91fe795f8b4 8987bf4bae64059d77a8 e4e5c86949c946e7ded6",
    3: "30cb76228b1b4d675e06 0449c2a603a68813b066 a38ed26951d67b6e4c90 2235bb78e35414c58f6e 4c41ba8c9e5f5ad8d59a 410cd0be63dfb03e8cb6",
}
# Insert short3 in its proper position.
expected[3] = expected[3].replace("410cd", "410cd") .split()
expected[3].insert(5, "410cd0be63dfb03e8cb6")
expected[3][-1] = "410cd0be63dfb03e8cb6"
# Read the turn-3 line literally: short3=cd? Use the actual printed strings.
expected[3] = ["30cb76228b1b4d675e06", "0449c2a603a68813b066",
               "a38ed26951d67b6e4c90", "2235bb78e35414c58f6e",
               "4c41ba8c9e5f5ad8d59a", "410cd0be63dfb03e8cb6"]
# The log supplied no short4 fingerprint distinct from short3 for K=3?
# Avoid relying on hand-counted tokens: compare only named entries below.
reference = {
    1: dict(zip(("W","E","P","s1","s2","s3","s4"), expected[1].split(), strict=True)),
    2: dict(zip(("W","E","P","s1","s2","s3","s4"), expected[2].split(), strict=True)),
    3: {"W":"30cb76228b1b4d675e06", "E":"0449c2a603a68813b066",
        "P":"a38ed26951d67b6e4c90", "s1":"2235bb78e35414c58f6e",
        "s2":"4c41ba8c9e5f5ad8d59a", "s3":"410cd0be63dfb03e8cb6"},
}
# Handle the K=3 short tables by comparing their exact legal maxima instead.
reference[3] = {k:v for k,v in reference[3].items() if k in ("W","E","P")}
short_max = {1:[-4968,-2574,-2166,-1758], 2:[-8778,-5484,-4452,-3576],
             3:[-12000,-7557,-3933,-2079]}

@lru_cache(None)
def row(q):
    # Find the LEAST admissible integer by binary search on the squared
    # inequality, independent of the integer-square-root rounding formula.
    h = np.arange(q+1, INF, dtype=np.int64)
    lo, hi = np.zeros_like(h), np.full_like(h, S)
    while np.any(lo < hi):
        m = (lo+hi)//2
        a = S*(q+h)-m*h
        yes = (a <= 0) | (a*a <= 4*S*S*q*h)
        lo, hi = np.where(yes,lo,m+1), np.where(yes,m,hi)
    v = np.zeros(INF+1, np.int64)
    v[q+1:INF] = lo
    v[INF] = S
    return v

def axes(alph):
    res = []
    for j, a in enumerate(alph):
        shp = [1]*len(alph)
        shp[j] = len(a)
        lo, hi = np.array(a, dtype=np.int64).T
        res.append((lo.reshape(shp), hi.reshape(shp)))
    return res

def configuration(r, first, block):
    widths = [(1,1)] + [(2,2)]*(r-1) + [(1,1)]
    assert 1 <= first and first+len(block) <= r+1
    widths[first:first+len(block)] = block
    return widths

def literal_score(widths, i, delta):
    r = len(widths)-1
    def high(j):
        return widths[j][1] if 0 <= j <= r else 0
    def capacity(j):
        if j < 0 or j > r:
            return (0,0,0)
        if j == 0:
            return (0,0,high(1))
        p = high(j-1) - ((high(j)==2) if 2 <= j < r else 0)
        m = high(j)-1
        if 2 <= j <= r-2:
            m = np.where(high(j)==2,0,m)
        n = high(j+1) - int(j+1 < r)
        return p,m,n
    def deg(j):
        return np.minimum(delta,sum(capacity(j)))
    if i == 0:
        q, h = np.broadcast_arrays(widths[1][0],deg(1))
        z = np.zeros(q.shape,np.int64)
        for t in np.unique(q):
            z = np.where(q==t,6*row(int(t))[h],z)
        return z

    cap = capacity(i)
    h = [deg(j) for j in (i-1,i,i+1)]
    biggest = np.maximum(np.where(cap[0]>0,h[0],0),
                         np.maximum(np.where(cap[1]>0,h[1],0),
                                    np.where(cap[2]>0,h[2],0)))
    def bound(send):
        # Reserve one left slot and, for senders, one right slot. Of all
        # remaining slots only the largest two matter for degrees <=3.
        first = second = 0
        for H,avail in zip(h,(cap[0]-1,cap[1],cap[2]-send),strict=True):
            for copy in (1,2):
                v = np.where(avail>=copy,H,0)
                second = np.maximum(second,np.minimum(first,v))
                first = np.maximum(first,v)
        ans = np.where(h[1]>=4,6*row(4)[biggest],0)
        for q in range(1+send,4):
            g = row(q)
            val = g[h[0]] + (g[h[2]] if send else 0)
            for slot,available in enumerate((first,second),start=2+send):
                if q>=slot:
                    val = val+g[available]
            ans = np.maximum(ans,np.where(h[1]>=q,(6//q)*val,0))
        return ans
    s = int(i<r)+int(i+1<r)
    base = 1 if i==r else 2
    w = widths[i][0]
    ordinary = bound(0)
    ans = base*SCALE + (w-s)*(ordinary-SCALE)
    if s:
        sender = bound(1)
        assert np.all(sender<=ordinary)
        ans = ans+s*(sender-SCALE)
    return np.where(w==1025,(base-23)*SCALE,ans)

def audit(K):
    I = BANDS if K==3 else [(i,i) for i in range(2,K+3)]
    T = [(1,1)]+(I if K==3 else I[:-1])
    D = INF if K==3 else K+2
    four = axes([I]*4)
    shape = (len(I),)*4
    W = np.empty(shape+(len(I),),dtype="<i4")
    E = np.empty(shape+(len(T),),dtype="<i4")
    compared = 0
    def calc(r, first, block, positions):
        cfg = configuration(r,first,block)
        return sum(literal_score(cfg,i,D) for i in positions)
    def same(a,b,context):
        nonlocal compared
        a,b = np.broadcast_arrays(a,b)
        bad = np.flatnonzero(a!=b)
        if bad.size:
            ix = np.unravel_index(int(bad[0]),a.shape)
            raise AssertionError((context,ix,int(a[ix]),int(b[ix])))
        compared += a.size

    # Bulk transition versus first-only, last-only, and simultaneous
    # first/last boundary windows (radius six is the overlap case).
    for j,band in enumerate(I):
        block = four+[band]
        W[...,j] = calc(8,2,block,[4])
        for r,i in ((7,3),(7,4),(6,3)):
            same(W[...,j],calc(r,i-2,block,[i]),("W",K,j,r,i))
    for j,band in enumerate(T):
        block = four+[band]
        E[...,j] = calc(7,3,block,[5,6,7])
        same(E[...,j],calc(5,1,block,[3,4,5]),("E",K,j))
    P = np.broadcast_to(calc(7,1,four,[0,1,2]),shape)
    same(P,calc(5,1,four,[0,1,2]),("P",K))
    tables = {"W":W,"E":E,"P":P}
    for r in range(1,5):
        al = [I]*(r-1)+[T]
        block = axes(al)
        A = calc(r,1,block,range(r+1))
        tables["s"+str(r)] = A
        excess = 1-2*r+sum(lo for lo,_ in block)
        ok = excess>=K if K==3 else excess==K
        maximum = int(A[ok].max())
        assert maximum == short_max[K][r-1], (K,r,maximum)
    digests = {k:sha256(np.asarray(v,dtype="<i4").tobytes()).hexdigest()[:20]
               for k,v in tables.items()}
    for k,target in reference[K].items():
        assert digests[k]==target,(K,k,digests[k],target)
    print("K",K,"positional overlap equalities",compared,
          "all short maxima",short_max[K],"score digests",digests,flush=True)

for K in (1,2,3):
    audit(K)
```
