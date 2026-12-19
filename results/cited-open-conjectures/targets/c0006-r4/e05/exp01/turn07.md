```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
from hashlib import file_digest
from shutil import copyfileobj
from math import comb
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
out = Path(mkdtemp(prefix="mc4-ap8-mindeg-", dir=".")).resolve()
print("Artifacts:", out, flush=True)
n = 25
hint = 0x334cb8b85c1f03f03f81fe07fc0ffc0ffe023fffffe011fff19ff808fff87bfc00
x = {e:i for i,e in enumerate(combinations(range(n),2),1)}
C = []
nv = len(x)

def fresh():
    global nv
    nv += 1
    return nv

def thresholds(ls, cap):
    if len(ls) <= 1:
        return list(ls)
    h = len(ls)//2
    a,b = thresholds(ls[:h],cap),thresholds(ls[h:],cap)
    z = [fresh() for _ in range(min(cap,len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(len(b)+1):
            t = i+j
            if 1 <= t <= len(z):
                C.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[z[t-1]])
            if t < len(z):
                C.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-z[t]])
    return z

def AND(p,q):
    z = fresh()
    C.extend([[-p,-q,z],[-z,p],[-z,q]])
    return z

def OR(p,q):
    return -AND(-p,-q)

# First test a necessary condition in isolation. Every vertex of an avoider
# has red degree <=14: orient each red edge by its side of common red
# neighbours, so every red triangle is cyclic and each directional
# neighbourhood is a blue clique of order <=7. Thus blue degree is >=10.
# The six alternating edge layers have at most 129 slots altogether;
# sum_v(deg_blue(v)-10) <= 8. Neither condition fixes any edge.
surplus = []
degree = {}
for v in range(n):
    adj = [-x[e] for e in x if v in e]
    z = degree[v] = thresholds(adj,19)
    C.extend([[z[9]],[-z[18]]])
    surplus.extend(z[10:18])
sur = thresholds(surplus,9)
C.append([-sur[8]])

# Exact outside-in prefix reachability. At level r, skip across a column
# (odd r) or down a row read right-to-left (even r). A next blue edge and
# an earlier reachable edge in the group extend the prefix by exactly one.
Z = {1:{e:-v for e,v in x.items()}}
slots = {}
for r in range(1,7):
    cur = Z[r]
    nxt = {}
    lo,hi = r//2, n-1-(r-1)//2
    groups = ([[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)] if r%2 else
              [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)])
    for ix,g in enumerate(groups):
        slots[r,ix] = g
        p = None
        for e in g:
            if p is not None:
                if r==6:
                    C.append([x[e],-p])
                else:
                    nxt[e] = AND(-x[e],p)
            p = cur[e] if p is None else OR(p,cur[e])
    if r<6:
        Z[r+1] = nxt

classes,larger = {},{}
for r in range(6,0,-1):
    for e,z in Z[r].items():
        if e not in larger:
            classes[r,e] = larger[e] = z
        else:
            p = larger[e]
            classes[r,e] = AND(z,-p)
            larger[e] = OR(p,z)

missing = []
for (r,ix),g in slots.items():
    ls = [classes[r,e] for e in g]
    y = fresh()
    C.append([y,*ls])
    C.extend([[-y,-u] for u in ls])
    for u,v in combinations(ls,2):
        C.append([-u,-v])
    missing.append(y)
assert len(missing)==129
mis = thresholds(missing,5)
C.append([-mis[4]])

def exact(z,h):
    return ([z[h-1]] if h else [])+([-z[h]] if h<len(z) else [])

for m in range(5):
    guard = [-p for p in exact(mis,m)]
    for u in exact(sur,8-2*m):
        C.append([*guard,u])

red4 = [[-x[a,b],-x[b,c],-x[c,d],-x[a,d]]
        for a,b,c,d in combinations(range(n),4)]
ph = [x[e] if hint>>i&1 else -x[e] for i,e in enumerate(combinations(range(24),2))]

def direct(pos):
    red = {e for e,u in x.items() if u in pos}
    m = sum(1<<(x[e]-1) for e in red)
    mc = sum(all(e in red for e in ((a,b),(b,c),(c,d),(a,d)))
             for a,b,c,d in combinations(range(n),4))
    ap = sum(not any(e in red for e in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
             for a,b,c,d,e,f,g,h in combinations(range(n),8))
    deg = [24-sum(v in e for e in red) for v in range(n)]
    print("mask",hex(m),"blue degrees",deg,"MC4",mc,"/",comb(n,4),
          "blue AP8",ap,"/",comb(n,8),flush=True)
    assert ap==0 and min(deg)>=10 and sum(deg)<=258
    if mc==0:
        (out/"witness.txt").write_text(f"{m:#x}\n{mc} {ap}\n")
    return mc

def run(tag,c,budget,verify_budget):
    with Glucose4(bootstrap_with=c,with_proof=True) as s:
        s.set_phases(ph)
        timer = Timer(budget,s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(tag,"result",ans,"conflicts",s.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,1),flush=True)
        if ans is None:
            return "unknown"
        if ans:
            mc = direct({u for u in s.get_model() if u>0})
            return "witness" if mc==0 else "relaxation-only"
        proof = out/(tag+".drup")
        s.prfile.seek(0)
        with proof.open("wb") as f:
            copyfileobj(s.prfile,f)
    with (out/(tag+".cnf")).open("w") as f:
        f.write(f"p cnf {nv} {len(c)}\n")
        for q in c:
            f.write(" ".join(map(str,q))+" 0\n")
    adds = 0
    deadline = min(start+286,monotonic()+verify_budget)
    with Minisat22(bootstrap_with=c) as ch,proof.open("rb") as f:
        root = False
        for line in f:
            if line.startswith(b"d "):
                continue
            q = list(map(int,line.split()))
            assert q and q.pop()==0
            if not root:
                ok,_ = ch.propagate(assumptions=[-u for u in q])
                assert not ok,("non-RUP",tag,adds,q)
                root = not ch.add_clause(q,no_return=False)
            adds += 1
            if not q:
                with proof.open("rb") as pf:
                    digest = file_digest(pf,"sha256").hexdigest()
                print(tag,"CHECKED",adds,"RUP additions; SHA256",digest,flush=True)
                return "checked"
            if adds%3000==0 and monotonic()>deadline:
                break
    print(tag,"proof retained but verification incomplete:",adds,flush=True)
    return "unchecked"

print("AP8-free minimum-blue-degree relaxation:",nv,len(C),flush=True)
status = run("mindeg-only",C,22,100)
if status not in ("witness","checked"):
    # Strengthen MC4 propagation using short circular arcs. On a chord ij
    # a shared red neighbour on either arc forbids every common red neighbour
    # on the other. If there is a shared neighbour on the short arc of k
    # vertices, the two endpoints have at most 23-k red incidences OUTSIDE.
    # Since d_R(v)=14-surplus(v), the counts A,B of their red neighbours
    # inside must satisfy A+B+surplus(i)+surplus(j)+2*x_ij >= k+5.
    C.extend(red4)
    for i in range(n):
        for dist in range(2,11):
            j = (i+dist)%n
            inner = [(i+s)%n for s in range(1,dist)]
            k = len(inner)
            def edge(v,w):
                return x[tuple(sorted((v,w)))]
            a = [edge(i,w) for w in inner]
            b = [edge(j,w) for w in inner]
            common = fresh()
            for u,v in zip(a,b):
                C.append([-u,-v,common])
            for w in range(n):
                if w not in inner and w!=i and w!=j:
                    C.append([-common,-edge(i,w),-edge(j,w)])
            # Merge exact red incidence counts and local blue degree surpluses.
            # Two distinct proxy literals avoid duplicate inputs for 2*x_ij.
            e = edge(i,j)
            copy = fresh()
            C.extend([[-copy,e],[copy,-e]])
            bits = thresholds(a+b+degree[i][10:18]+degree[j][10:18]+[e,copy],k+5)
            C.append([-common,bits[k+4]])
    print("Arc-strengthened N25 instance:",nv,len(C),flush=True)
    if status=="relaxation-only":
        # The relaxation alone cannot settle this target. Split by the exact
        # blue degree of vertex 1. Its red neighbours are two blue cliques;
        # its blue neighbours lie to its right, making this cut asymmetric.
        # Check red degree 14 first, then the remaining boundary degrees.
        # Use the narrow cut by endpoint degree rather than fixing any edges.
        order = [10,11,12,13,14,15,16,17,18]
    else:
        order = [None,10,11,12,13,14,15,16,17,18]
    results = {}
    for d in order:
        remaining = start+266-monotonic()
        if remaining<3:
            break
        units = [] if d is None else [[v] for v in exact(degree[0],d)]
        results[d] = run("arc-"+str(d),C+units,min(19,remaining),37)
        if results[d]=="witness" or (d is None and results[d]=="checked"):
            break
    print("Minimum-degree relaxation",status,"arc results",results,flush=True)
```
