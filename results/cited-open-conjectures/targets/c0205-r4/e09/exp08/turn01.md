```python
from pathlib import Path
import tempfile, sys, random, json, time
from itertools import combinations
from collections import Counter

work = Path(tempfile.mkdtemp(prefix="shore-cut-", dir=".")).resolve()
core = r'''
from itertools import combinations

seed = (164,305,168,338,329,196,148,38,11)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def setup(t):
    f = [i for i in range(9) for _ in range(1 if i in (0,6) else t)]
    n = len(f)
    u,v = f.index(1), f.index(5)
    X = sum(1<<i for i,a in enumerate(f) if a in (1,3,4,8))
    S = (1<<f.index(0)) | (1<<f.index(6))
    A = [sum(1<<j for j,b in enumerate(f)
             if i!=j and (a==b or (seed[a]>>b)&1)
             and ((a,b)!=(1,5) or (i,j)==(u,v)))
         for i,a in enumerate(f)]
    return f,u,v,X,S,A

def reach(A,u,S):
    seen = front = 1<<u
    while front:
        z = 0
        for i in bits(front):
            z |= A[i]
        front = z & ~(seen|S)
        seen |= front
    return seen

def path(A,u,v,S):
    # Return the internal-vertex mask of one path, or None.
    front = seen = 1<<u
    layers = []
    while not (front>>v)&1:
        layers.append(front)
        z = 0
        for i in bits(front):
            z |= A[i]
        front = z & ~(seen|S)
        if not front:
            return None
        seen |= front
    m = 0
    for layer in reversed(layers[1:]):
        v = next(i for i in bits(layer) if A[i] & (1<<v))
        m |= 1<<v
    return m

def fail(A,u,v):
    # In a graph with uv removed, any blocking pair hits the first
    # path at i and then hits a path avoiding i at another vertex j.
    p = path(A,u,v,0)
    if p is None:
        return 0
    seen = set()
    for i in bits(p):
        q = path(A,u,v,1<<i)
        if q is None:
            return 1<<i
        for j in bits(q):
            s = (1<<i)|(1<<j)
            if s not in seen:
                seen.add(s)
                if not reach(A,u,s) & (1<<v):
                    return s
    return None

def checks(A):
    n = len(A)
    full = (1<<n)-1
    B = [sum(1<<i for i,row in enumerate(A) if row>>j&1) for j in range(n)]
    good = total = 0
    for k in range(3):
        for ss in combinations(range(n),k):
            s = sum(1<<i for i in ss)
            rem = full^s
            u = (rem & -rem).bit_length()-1
            total += 1
            good += reach(A,u,s)==rem and reach(B,u,s)==rem
    return good,total

def certify(t,A):
    f,u,v,X,S,allowed = setup(t)
    n = len(A)
    full = (1<<n)-1
    assert len(allowed)==n and all(not (a & ~b) for a,b in zip(A,allowed))
    assert {(f[i],f[j]) for i,row in enumerate(A) for j in bits(row) if f[i]!=f[j]} == {
        (i,j) for i in range(9) for j in bits(seed[i])}
    d = [a.bit_count() for a in A]
    B = [sum(1<<i for i,a in enumerate(A) if a>>j&1) for j in range(n)]
    c = [a.bit_count() for a in B]
    assert all(min(x,y)>=3 and max(x,y)>=4 for x,y in zip(c,d))
    assert d[u]>=4 and c[v]>=4
    W,H,bad = {},{},[]
    for i,row in enumerate(A):
        for j in bits(row):
            a = (i,j)
            A[i] ^= 1<<j
            if a==(u,v):
                x,s = X,S
            elif d[i]==3:
                x,s = 1<<i,A[i]
            elif c[j]==3:
                s = B[j]^(1<<i)
                x = full ^ (s|(1<<j))
            else:
                s = fail(A,i,j)
                x = None if s is None else reach(A,i,s)
            A[i] ^= 1<<j
            if s is None:
                bad.append(a)
                continue
            assert s.bit_count()==2 and not x&s
            y = full^(x|s)
            assert x>>i&1 and y>>j&1
            assert [(p,q) for p in bits(x) for q in bits(A[p]&y)]==[a]
            W[a] = (x,s)
            if d[i]>3 and c[j]>3:
                H[a] = (x,s,y)
    for ((i,j),(x,s,y)),((a,b),(xx,ss,yy)) in combinations(H.items(),2):
        assert (i!=a or not y&yy) and (j!=b or not x&xx)
    return W,H,bad

def greedy(t,rng):
    f,u,v,X,S,A = setup(t)
    n = len(A)
    edges = [(i,j) for i,row in enumerate(A) for j in bits(row)]
    cnt = {}
    out = [a.bit_count() for a in A]
    inc = [sum(row>>i&1 for row in A) for i in range(n)]
    for i,j in edges:
        pair = f[i],f[j]
        cnt[pair] = cnt.get(pair,0)+1
    rng.shuffle(edges)
    for i,j in edges:
        if (i,j)==(u,v) or out[i]<=3 or inc[j]<=3:
            continue
        if out[i]==4 and (i==u or inc[i]==3):
            continue
        if inc[j]==4 and (j==v or out[j]==3):
            continue
        pair = f[i],f[j]
        if f[i]!=f[j] and cnt[pair]==1:
            continue
        A[i] ^= 1<<j
        if fail(A,i,j) is not None:
            A[i] ^= 1<<j
        else:
            cnt[pair] -= 1
            out[i] -= 1
            inc[j] -= 1
    return A
'''
(work/"shorecore.py").write_text(core)
sys.path.insert(0,str(work))
from shorecore import setup, checks, greedy, certify
print("workspace",work,flush=True)
for t in (2,3):
    f,u,v,X,S,A = setup(t)
    ck = checks(A)
    assert ck[0]==ck[1]
    print("t",t,"fiber labels",f,"plant",(u,v),"maximal graph checks",ck,flush=True)
    rng = random.Random(261014979+t)
    best = None
    hist = Counter()
    start = time.monotonic()
    for it in range(1,3001):
        a = greedy(t,rng)
        w,h,bad = certify(t,a)
        score = len(bad),-len(h)
        hist[len(bad)] += 1
        if best is None or score<best:
            best = score
            good,total = checks(a)
            assert good==total
            record = dict(t=t,trial=it,rows=a,checks=[good,total],
                          critical_heavy=[[i,j,x,s] for (i,j),(x,s,y) in h.items()],
                          dispensable=bad,all_witnesses=[[i,j,x,s] for (i,j),(x,s) in w.items()])
            (work/f"best{t}.json").write_text(json.dumps(record))
        if not bad or time.monotonic()-start>62:
            break
    r = json.loads((work/f"best{t}.json").read_text())
    print("t",t,"trials",it,"dispensable histogram",sorted(hist.items()),
          "best trial",r["trial"],"rows",r["rows"],"checks",r["checks"],
          "critical heavy [tail,head,Xmask,Smask]",r["critical_heavy"],
          "dispensable heavy",r["dispensable"],flush=True)
    if not r["dispensable"]:
        print("ALL WITNESSES",r["all_witnesses"],flush=True)
```
