```python
import os, shutil, subprocess, tempfile, time, json
from pathlib import Path
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import lcm, gcd
from itertools import product
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="ht26-"))
print("work:", work, flush=True)
tools = {s: shutil.which(s) for s in ("plantri", "buckygen", "fullgen", "c++", "cc")}
print("generators/compiler:", tools, flush=True)

if tools["plantri"]:
    for k in (13, 14, 15):
        p = subprocess.run([tools["plantri"], "-m4", "-d", "-g", str(k)],
                           capture_output=True, check=True, timeout=60)
        lines = [s.removeprefix(b">>graph6<<") for s in p.stdout.splitlines()]
        lines = [s for s in lines if s]
        assert all(s[0] == 63 + 2*k-4 and len(s) == 1+((2*k-4)*(2*k-5)//2+5)//6
                   for s in lines)
        if k in (13, 14):
            assert len(lines) == {13:525, 14:2472}[k]
        else:
            (work/"order26.g6").write_bytes(b"\n".join(lines)+b"\n")
        print("triangulation dual census:", 2*k-4, len(lines), flush=True)

solver_source = r'''
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, lcm
import numpy as np
import networkx as nx
from scipy.optimize import linprog

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def rooted(rot, v, a, direction):
    order = [v]
    ids = {v:0}
    incoming = {v:a}
    code = []
    for u in order:
        nbr = rot[u]
        k = nbr.index(incoming[u])
        for i in range(len(nbr)):
            z = nbr[(k+i*direction) % len(nbr)]
            if z not in ids:
                ids[z] = len(order)
                order.append(z)
                incoming[z] = u
            code.append(ids[z])
    return code, order

def orbits(rot):
    n = len(rot)
    base, order = rooted(rot, 0, rot[0][0], 1)
    images = [set() for _ in rot]
    aut = 0
    for v in range(n):
        for a in rot[v]:
            for sign in (-1,1):
                code, seq = rooted(rot,v,a,sign)
                if code == base:
                    aut += 1
                    for x,y in zip(order,seq):
                        images[x].add(y)
    O = sorted({tuple(sorted(s)) for s in images})
    assert sorted(x for s in O for x in s) == list(range(n))
    return O, aut

def integerize(xs):
    L = lcm(*(x.denominator for x in xs))
    a = [int(x*L) for x in xs]
    g = gcd(*a)
    assert g > 0
    return [v//g for v in a]

def certify(G):
    n = len(G)
    assert set(G) == set(range(n)) and all(d==3 for _,d in G.degree())
    assert nx.number_of_selfloops(G)==0 and not any(nx.triangles(G).values())
    planar, E = nx.check_planarity(G)
    assert planar
    rot = [tuple(E.neighbors_cw_order(i)) for i in range(n)]
    O, aut = orbits(rot)
    om = [sum(1<<v for v in s) for s in O]
    sizes = [len(s) for s in O]
    closed = [(1<<i) | sum(1<<j for j in G[i]) for i in range(n)]
    allv = (1<<n)-1

    # Bron--Kerbosch on the complement. Nonnegative prices attain their
    # maximum on a maximal independent set.
    reps = {}
    def maximal(R,P,X):
        if not P:
            if not X:
                reps.setdefault(tuple((R&m).bit_count() for m in om),R)
            return
        U = X if X else P
        u = (U & -U).bit_length()-1
        choices = P & closed[u]
        while choices:
            b = choices & -choices
            choices ^= b
            v = b.bit_length()-1
            maximal(R|b, P & ~closed[v], X & ~closed[v])
            P ^= b
            X |= b
    maximal(0,allv,0)
    alpha = max(map(sum,reps))
    for s in O:
        b = 1<<s[0]
        reps.setdefault(tuple((b&m).bit_count() for m in om),b)
    profiles = list(reps)
    M = np.array(profiles,dtype=np.float64)
    active = np.array([sum(p) in (1,alpha) for p in profiles])
    while True:
        idx = np.flatnonzero(active)
        lp = linprog(np.ones(len(idx)), A_ub=-M[idx].T, b_ub=-np.array(sizes),
                     bounds=(0,None),method="highs-ds")
        assert lp.success, lp.message
        prices = -lp.ineqlin.marginals
        values = np.einsum("ij,j->i",M,prices)
        viol = np.flatnonzero((~active) & (values>1+1e-8))
        if not len(viol):
            break
        # Include a maximum-price column and a batch of other violated ones.
        take = viol[np.argsort(values[viol],kind="stable")[-32:]]
        active[take] = True

    support = [(int(i),F(float(x)).limit_denominator(10**7))
               for i,x in zip(idx,lp.x) if x>1e-10]
    mult = integerize([x for _,x in support])
    law = [(reps[profiles[i]],a) for (i,_),a in zip(support,mult)]
    total = sum(mult)
    for mask,a in law:
        assert a>0 and all((closed[v]&mask)==1<<v for v in bits(mask))
    coverage = [sum(a*(mask&m).bit_count() for mask,a in law) for m in om]
    upper = max(F(total*k,c) for k,c in zip(sizes,coverage))

    ow = integerize([F(max(0.,float(x))).limit_denominator(10**7) for x in prices])
    w = [0]*n
    for s,a in zip(O,ow):
        for v in s:
            w[v] = a
    @lru_cache(None)
    def mwis(S):
        if not S: return 0
        b = S & -S
        v = b.bit_length()-1
        return max(mwis(S^b), w[v]+mwis(S & ~closed[v]))
    A = mwis(allv)
    W = sum(w)
    lower = F(W,A)
    assert lower <= upper
    return dict(n=n,graph6=nx.to_graph6_bytes(G,header=False).strip().decode(),
                alpha=alpha,aut=aut,orbits=O,law=law,coverage=coverage,
                total=total,w=w,W=W,A=A,D=3*W-8*A,
                lower=str(lower),upper=str(upper))
'''
(work/"solver.py").write_text(solver_source)
exec(compile(solver_source,"solver.py","exec"))

# Enumerate fullerene duals by growing a triangulated disk, degree 5 or 6.
# Do not assume spiral generation is exhaustive: require the known count of
# pairwise nonisomorphic graphs separately at each order.
expected = {26:1,28:2,30:3,32:6,34:6,36:15,38:17,40:40}
found = defaultdict(list)
buckets = defaultdict(list)
done = set()

def register(adj):
    n = 2*len(adj)-4
    if n not in expected or n in done: return
    T = nx.Graph()
    T.add_nodes_from(range(len(adj)))
    T.add_edges_from((i,j) for i,s in enumerate(adj) for j in bits(s) if i<j)
    h = nx.weisfeiler_lehman_graph_hash(T,iterations=4)
    bucket = buckets[n,h]
    if any(nx.is_isomorphic(T,H) for H in bucket): return
    ok,E = nx.check_planarity(T)
    assert ok
    seen, owner = set(), {}
    count = 0
    for u,v in E.edges():
        if (u,v) in seen: continue
        face = E.traverse_face(u,v,seen)
        assert len(face)==3
        for a,b in zip(face,face[1:]+face[:1]):
            owner[a,b] = count
        count += 1
    G = nx.Graph()
    G.add_nodes_from(range(count))
    G.add_edges_from((f,owner[b,a]) for (a,b),f in owner.items())
    assert count==n and set(dict(T.degree()).values())=={5,6}
    assert sum(d==5 for _,d in T.degree())==12
    bucket.append(T)
    found[n].append(G)
    if len(found[n])==expected[n]:
        done.add(n)
        print("fullerene census filled:",n,len(found[n]),flush=True)

def grow(adj, target, boundary, fives, sixes):
    if len(done)==len(expected) or len(adj)>=22: return
    z = len(adj)
    for d in (5,6):
        nf,ns = fives+(d==5),sixes+(d==6)
        if nf>12 or ns>10: continue
        a = adj.copy()+[0]
        t = target+(d,)
        B = boundary.copy()
        for v in (B[-1],B[0]):
            a[v] |= 1<<z
            a[z] |= 1<<v
        B.append(z)
        while True:
            deg = [a[v].bit_count() for v in B]
            if any(k>t[v] for k,v in zip(deg,B)): break
            sat = next((i for i,(k,v) in enumerate(zip(deg,B)) if k==t[v]),None)
            if sat is None:
                grow(a,t,B,nf,ns)
                break
            if len(B)==3:
                if all(k==t[v] for k,v in zip(deg,B)):
                    register(a)
                break
            u,v = B[sat-1], B[(sat+1)%len(B)]
            if a[u] & (1<<v): break
            a[u] |= 1<<v
            a[v] |= 1<<u
            B.pop(sat)

for t in product((5,6),repeat=3):
    grow([6,5,3],t,[0,1,2],t.count(5),t.count(6))
    if len(done)==len(expected): break

print("fullerenes generated:",{n:len(found[n]) for n in expected},flush=True)
rows = []
with (work/"fullerene-certificates.jsonl").open("w") as out:
    for n in expected:
        subset = []
        for G in found[n]:
            r = certify(G)
            out.write(json.dumps(r)+"\n")
            subset.append(r)
            rows.append(r)
            if r["D"]>0:
                print("OBSTRUCTION",json.dumps(r),flush=True)
        if subset:
            top = max(subset,key=lambda r:F(r["upper"]))
            print("order",n,"checked",len(subset),"exact chi_f histogram",
                  dict(Counter(r["upper"] for r in subset if r["upper"]==r["lower"])),
                  "unequal endpoints",sum(r["upper"]!=r["lower"] for r in subset),
                  "largest certified upper bound",top["upper"],flush=True)
if rows:
    top = max(rows,key=lambda r:F(r["upper"]))
    print("extremal fullerene certificate:",json.dumps(top),flush=True)
print("elapsed",round(time.monotonic()-start,2),"seconds",flush=True)
```
