```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic

import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

start = monotonic()
pending = [1038,1039,1041,1043,1046,1049,1056,1058,1064,1065,1067,
           1068,1069,1070,1092,1105,1106,1107,1108,1110,1135,1146,
           1148,1152,1153,1161,1163]
V, X, Y = 4095, 63, 4032
bits = [tuple(i for i in range(12) if m >> i & 1) for m in range(4096)]
pc = np.array([len(t) for t in bits], dtype=np.int16)
seps = [(1 << i) | (1 << j) for i,j in combinations(range(12),2)]
dels = [0] + [1 << i for i in range(12)] + seps

# Rebuild the same sorted list of part-preserving tree representatives.
trees = set()
for g in nx.nonisomorphic_trees(12):
    depth = nx.single_source_shortest_path_length(g,0)
    if sum(d % 2 for d in depth.values()) != 6:
        continue
    for flip in (0,1):
        def rooted(i,p):
            return ((depth[i]^flip)&1,
                    tuple(sorted(rooted(j,i) for j in g[i] if j != p)))
        tree = min(rooted(i,-1) for i in g)
        H, nxt = [0]*6, [0,6]
        def visit(t,parent=-1):
            c,children = t
            i = nxt[c]
            nxt[c] += 1
            if parent != -1:
                x,y = sorted((i,parent))
                H[y-6] |= 1 << x
            for child in children:
                visit(child,i)
        visit(tree)
        trees.add(tuple(H))
trees = sorted(trees)
assert len(trees) == 316
offset = 384+468

arcs = [(i,j) for i in range(12) for j in range(12)
        if i != j and not i >= 6 > j]
var = {e:i for i,e in enumerate(arcs,1)}
P,Q = [],[]
for s in seps:
    alive = V^s
    p = (alive-1)&alive
    while p:
        q = alive^p
        if p.bit_count() >= 2 and q.bit_count() >= 2:
            P.append(p)
            Q.append(q)
        p = (p-1)&alive
P,Q = np.array(P,dtype=np.int32),np.array(Q,dtype=np.int32)
px,py,qx,qy = P&63,P>>6,Q&63,Q>>6
xkey,ykey,hkey = px*64+qx,qy*64+py,py*64+qx
a,b = np.arange(4096)//64,np.arange(4096)%64
six = np.arange(64)

@lru_cache(maxsize=128)
def side(deg):
    cap = np.zeros(4096,dtype=np.int16)
    need = np.zeros_like(cap)
    supply = np.zeros_like(cap)
    ok = (a&b)==0
    for j,d in enumerate(deg):
        aj,bj = (a>>j)&1,(b>>j)&1
        c = 4-d
        ok &= (bj==0) | (c<=5-pc[a])
        cap += (1-bj)*np.minimum(c,pc[a]-aj)
        need += bj*c
        supply += (1-aj)*np.minimum(3,pc[b]-bj)
    lower = np.maximum(3*pc[a]-cap,pc[a]*np.maximum(0,pc[b]-2))
    return ok & (need<=supply) & (lower<=5-np.maximum(0,3-pc[a])), lower

subs = []
for m in range(4096):
    t,ss = m,[]
    while t:
        ss.append(t)
        t = (t-1)&m
    subs.append(np.array(ss+[0],dtype=np.int32))

# Lemma 2.1: cuts of heavy arcs entering one head have disjoint P's;
# cuts of heavy arcs leaving one tail have disjoint Q's. For each such
# star, enforce simultaneous disjointness, not just pairwise support.
def minima(ms):
    covered = np.zeros(4096,dtype=bool)
    out = []
    for m in sorted(map(int,np.unique(ms)),key=lambda t:(len(bits[t]),t)):
        if not covered[m]:
            out.append(m)
            covered[m | subs[V^m]] = True
    return tuple(out)

def pack(families):
    ok = np.ones(4096,dtype=bool)
    for family in families:
        nxt = np.zeros(4096,dtype=bool)
        for m in family:
            t = subs[V^m]
            nxt[m|t] |= ok[t]
        ok = nxt
    return ok

def star_filter(opts,groups):
    while True:
        old = sum(map(len,opts))
        for shore,group in groups:
            fam = [minima(shore[opts[e]]) for e in group]
            for i,e in enumerate(group):
                supported = pack(fam[:i]+fam[i+1:])
                opts[e] = opts[e][supported[V ^ shore[opts[e]]]]
                if not len(opts[e]):
                    return False
        if sum(map(len,opts)) == old:
            return True

def reach(rows,src,alive):
    r = 1 << src
    while True:
        t = r
        for i in bits[r]:
            t |= rows[i]&alive
        if t == r:
            return r
        r = t

def badcuts(rows,ds):
    rev = [sum(1<<i for i in range(12) if rows[i]>>j&1) for j in range(12)]
    for s in ds:
        alive = V^s
        src = bits[alive][0]
        r = reach(rows,src,alive)
        if r != alive:
            yield r,alive^r
        else:
            r = reach(rev,src,alive)
            if r != alive:
                yield alive^r,r

def certify(rows):
    assert len(dels)==79 and not list(badcuts(rows,dels))
    assert [(sum(r>>i&1 for r in rows),len(bits[rows[i]])) for i in range(12)] == [(4,3)]*6+[(3,4)]*6
    cert = []
    for u,row in enumerate(rows):
        for v in bits[row]:
            d = rows.copy()
            d[u] ^= 1<<v
            for s in seps:
                if s & ((1<<u)|(1<<v)):
                    continue
                p = reach(d,u,V^s)
                if not (p>>v&1):
                    q = V^s^p
                    assert [(i,j) for i in bits[p] for j in bits[rows[i]&q]] == [(u,v)]
                    cert.append((u,v,p,s,q))
                    break
    return cert

def test(H):
    hd = tuple(sum(m>>j&1 for m in H) for j in range(6))
    td = tuple(len(bits[m]) for m in H)
    edges = [(i+6,j) for i in range(6) for j in bits[H[i]]]
    assert len(edges)==11 and max(hd+td)<=4
    ox,lx = side(hd)
    oy,ly = side(td)
    ok = ox[xkey] & oy[ykey] & (lx[xkey]+ly[ykey]<=5)
    tab = np.zeros((64,64),dtype=np.int64)
    for m in range(1,64):
        l = m&-m
        i = l.bit_length()-1
        tab[m] = tab[m-l] | ((six&H[i]).astype(np.int64) << (6*i))
    z = tab.ravel()[hkey]
    opts = [np.flatnonzero(ok & (z == 1<<(6*(u-6)+v))) for u,v in edges]
    assert all(map(len,opts))
    groups = []
    for vertex in range(12):
        ix = [i for i,edge in enumerate(edges) if vertex in edge]
        if len(ix)>1:
            groups.append((P if vertex<6 else Q,ix))
    groups.sort(key=lambda t:-len(t[1]))
    before = sum(map(len,opts))
    if not star_filter(opts,groups):
        return "star-infeasible",before,0
    after = sum(map(len,opts))
    cnf,top = [],len(var)
    def exact(lits,k):
        nonlocal top
        enc = CardEnc.equals(lits,bound=k,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        cnf.extend(enc.clauses)
    def fresh(n):
        nonlocal top
        t = list(range(top+1,top+n+1))
        top += n
        return t
    for i in range(12):
        exact([v for (u,_),v in var.items() if u==i],3 if i<6 else 4-td[i-6])
        exact([v for (_,w),v in var.items() if w==i],4-hd[i] if i<6 else 3)
    for s in seps:
        cnf.append([var[i,j] for i in bits[X&~s] for j in bits[Y&~s]])
    def require_cross(p,q):
        return [var[i,j] for i in bits[p] for j in bits[q] if (i,j) in var]
    for ci in np.flatnonzero(ok & (z==0)):
        cnf.append(require_cross(int(P[ci]),int(Q[ci])))
    flags = []
    for e,cs in enumerate(opts):
        fp,fq,fs = fresh(12),fresh(12),fresh(12)
        flags.append((fp,fq))
        sel = fresh(len(cs))
        cnf.append(sel)
        masks = (P[cs],Q[cs],V^P[cs]^Q[cs])
        for i in range(12):
            clause = [fp[i],fq[i],fs[i]]
            cnf.append(clause)
            for x,y in combinations(clause,2):
                cnf.append([-x,-y])
            for flag,ms in zip(clause,masks):
                supports = np.flatnonzero((ms>>i)&1)
                cnf.append([-flag]+[sel[int(k)] for k in supports])
                for k in supports:
                    cnf.append([-sel[int(k)],flag])
        for (u,v),lit in var.items():
            cnf.append([-fp[u],-fq[v],-lit])
    for shore,group in groups:
        direction = 0 if shore is P else 1
        for e,f in combinations(group,2):
            for i in range(12):
                cnf.append([-flags[e][direction][i],-flags[f][direction][i]])
    with Minisat22(bootstrap_with=cnf) as sat:
        while True:
            sat.conf_budget(30000)
            res = sat.solve_limited()
            if res is not True:
                return ("UNSAT" if res is False else "budget"),before,after
            model = set(sat.get_model())
            rows = [0]*6+list(H)
            for (u,v),lit in var.items():
                if lit in model:
                    rows[u] |= 1<<v
            bad = list(badcuts(rows,dels))
            if not bad:
                cert = certify(rows)
                assert len(cert)==42
                print("SOLUTION",rows,"79/79; (u,v,P,S,Q) masks",cert,flush=True)
                return "SAT",before,after
            for p,q in bad:
                assert not any((rows[i]&q) for i in bits[p])
                sat.add_clause(require_cross(p,q))

assert len(certify([100,152,289,530,38,25,1285,2570,1105,2210,2372,1672]))==34
stats,left = Counter(),[]
for k,n in enumerate(pending):
    if monotonic()-start > 245:
        left.extend(pending[k:])
        break
    out,before,after = test(trees[n-offset])
    stats[out] += 1
    print(n, out, "cut options", before, "->", after,
          "elapsed",round(monotonic()-start,1),flush=True)
    if out=="budget":
        left.append(n)
    if out=="SAT":
        break
print("Disposition of remaining 27:",dict(stats),"unresolved:",left,flush=True)
```
