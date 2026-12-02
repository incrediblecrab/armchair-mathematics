```python
from pathlib import Path
from tempfile import mkdtemp
import runpy

work = Path(mkdtemp(prefix="dd-splits-"))
module = work / "experiment.py"
module.write_text(r'''
from collections import Counter
from pathlib import Path
from time import monotonic
import json

def gray(r):
    return r ^ (r >> 1)

def rank(w):
    r = w
    while w:
        w >>= 1
        r ^= w
    return r

def rotations(w,n):
    return [((w << i) & ((1 << n)-1)) | (w >> (n-i)) for i in range(n)]

def extreme(n,N,r,s):
    t = r + (r&1)
    d = N-1 + 2*(r&1)
    y = t
    best = None
    for i in range(1,n):
        m = 1 << i
        y <<= 1
        if y > d:
            y = 2*d-y
        if y < t:
            h = ((r >> (n-i))+1) & ~1
            v = m-s
            if best is None or s*(h*best[1]-best[0]*v) > 0:
                best = (h,v,i)
                delta = s*(h*d-t*v)
                bound = 2*t*v
        if best is not None and (2*m-s)*delta >= bound:
            break
    return best

def seek(n,N,r,s,lo,hi,cap,trace=None):
    jumps = 0
    while lo <= r <= hi:
        if jumps == cap:
            return -2,r,jumps
        w = extreme(n,N,r,s)
        if w is None:
            return r,r,jumps
        h,v,i = w
        f = N*h//v
        if f >= N:
            nxt = N if s > 0 else N-1
        else:
            cmp = (f+(f&1))*v-h*(N-1+2*(f&1))
            nxt = f+s if s*cmp < 0 else f
        assert s*(nxt-r) > 0
        if trace is not None:
            trace.append((r,nxt,i,h//2))
        r = nxt
        jumps += 1
    return -1,r,jumps

def cert(n,p,j,a,b):
    N = 1 << n
    C = j << (n-p)
    x,y = gray(a),gray(b)
    rx,ry = rotations(x,n),rotations(y,n)
    assert min(map(rank,rx)) == a and min(map(rank,ry)) == b
    period = next(i for i in range(1,n+1) if rx[i%n] == x)
    left,right = [],[]
    assert seek(n,N,C-1,-1,a,C-1,N,left)[0] == a
    assert seek(n,N,C,1,C,b,N,right)[0] == b
    return dict(n=n,p=p,j=j,C=C,a=a,b=b,words=[format(u,f"0{n}b") for u in (x,y)],
                period=period,root_weight=(x >> (n-period)).bit_count(),
                distances=[(x^v).bit_count() for v in ry],left=left,right=right,
                cover_encoding="(current,next,i,k); open interval 2k/(2^i+1) to 2k/(2^i-1)")

def accept(st,n,p,j,a,b,sa,sb,record):
    C = j << (n-p)
    st["occupied"] += 1
    if not (a&1) and b&1:
        st["target"] += 1
        d = (gray(a)^gray(b)).bit_count()
        assert (d==1) == (a+b==2*C-1)
        if d != 1:
            st["mismatch"] += 1
            hit = cert(n,p,j,a,b)
            record["hits"].append(hit)
            print("CANDIDATE",hit,flush=True)
        item = [b-a,n,p,j,a,b,sa,sb]
        if not record["largest"] or item > record["largest"]:
            record["largest"] = item

def scan(n,cap,directory=None):
    N = 1 << n
    st = Counter()
    record = dict(n=n,largest=[],hits=[],pending=[])
    for p in range(1,15):
        H = 1 << (n-p)
        for j in range(1,1<<p,2):
            C = j*H
            lo,hi = max(1,C-H), min(N//2-1,C+H-1)
            st["cuts"] += 1
            if not lo < C <= hi:
                st["empty"] += 1
                continue
            a,ar,sa = seek(n,N,C-1,-1,lo,C-1,cap)
            st["jumps"] += sa
            if a == -1:
                st["empty"] += 1
                continue
            b,br,sb = seek(n,N,C,1,C,hi,cap)
            st["jumps"] += sb
            if b == -1:
                st["empty"] += 1
            elif -2 in (a,b):
                record["pending"].append([p,j,a,ar,sa,b,br,sb])
            else:
                accept(st,n,p,j,a,b,sa,sb,record)
    assert st["cuts"] == st["empty"]+st["occupied"]+len(record["pending"])
    record["stats"] = dict(st)
    if directory is not None:
        (Path(directory)/f"n{n}.json").write_text(json.dumps(record))
    return record
''')
E = runpy.run_path(str(module))
print("workspace",work,flush=True)
from time import monotonic
start = monotonic()
for n in [40,41,64,127,128,*range(42,56)]:
    result = E["scan"](n,192,work)
    print(n,result["stats"],"pending",len(result["pending"]),
          "first pending (p,j)",[v[:2] for v in result["pending"][:5]],
          "largest span",result["largest"][:4],"elapsed",round(monotonic()-start,2),flush=True)
```
