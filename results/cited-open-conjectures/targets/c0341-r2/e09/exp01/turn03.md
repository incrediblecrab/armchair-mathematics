```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
import numpy as np

start = monotonic()
P = [sum(1 << i for i in s) for s in combinations(range(5), 2)]
adj = np.array([[not (a & b) for b in P] for a in P])
walk = [np.eye(10, dtype=bool)]
for _ in range(6):
    walk.append(walk[-1] @ adj)
edge = [walk[2*d] & walk[7-2*d] for d in (1,2,3)]

def sig(t):
    return tuple(sorted(sum(((P[a] >> c) & 1) << i for i,a in enumerate(t))
                        for c in range(5)))
triples = list(product(range(10), repeat=3))
sigs = sorted({sig(t) for t in triples})
orbit = np.array([sigs.index(sig(t)) for t in triples]).reshape(10,10,10)
group = [tuple(P.index(sum(1 << p[c] for c in range(5) if a >> c & 1))
               for a in P) for p in permutations(range(5))]

def reps(n):
    rows = []
    def visit(t, stab):
        if len(t) == n:
            rows.append(t)
            return
        for a in range(10):
            if all(p[a] >= a for p in stab):
                visit(t+(a,), [p for p in stab if p[a] == a])
    visit((), group)
    return np.array(rows, dtype=np.uint8)

def packed(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def decode(t):
    return (t//9+1,t//3%3+1,t%3+1)

full = {}
for t in range(27):
    x,y,z = decode(t)
    if 2*max(x,y,z) <= x+y+z <= 7:
        valid = edge[x-1][:,:,None] & edge[y-1][:,None,:] & edge[z-1][None,:,:]
        full[t] = sum(1 << int(h) for h in np.unique(orbit[valid]))

def geometry(n):
    E = [e for e in combinations(range(n),2) if n==4 or e[1]-e[0]!=3]
    F = list(combinations(range(4),3)) if n==4 else list(product((0,3),(1,4),(2,5)))
    def eid(a,b):
        return E.index(tuple(sorted((a,b))))
    FE = [tuple(eid(i,j) for i,j in combinations(f,2)) for f in F]
    seq = np.arange(3**len(E), dtype=np.int32)
    D = np.column_stack([(seq//3**i%3).astype(np.uint8) for i in range(len(E))])
    ft = np.column_stack([9*D[:,i]+3*D[:,j]+D[:,k] for i,j,k in FE])
    ok = np.isin(ft,list(full)).all(axis=1)
    if n==6:
        for i,j in combinations(range(3),2):
            s = (i,j,i+3,j+3)
            ev = 2*(1+D[:,[eid(s[h],s[(h+1)%4]) for h in range(4)]])
            for w in product((0,1), repeat=4):
                if sum(w)%2:
                    ok &= np.where(w,7-ev,ev).sum(axis=1)>=7
    C = reps(n)
    eb = [[packed(edge[d][C[:,i],C[:,j]]) for d in range(3)] for i,j in E]
    fb = []
    for i,j,k in F:
        o = orbit[C[:,i],C[:,j],C[:,k]]
        fb.append([packed(o==h) for h in range(len(sigs))])
    rows = []
    for r,s in zip(D[ok],ft[ok]):
        d,ts = r.tobytes(),s.tobytes()
        colors = eb[0][d[0]]
        for j in range(1,len(d)):
            colors &= eb[j][d[j]]
        rows.append((d,ts,colors))
    print("piece, ordered metrics, global coloring orbits:",n,len(rows),len(C),flush=True)
    return rows,fb

def minima(seq):
    out = []
    for m in sorted(set(seq), key=lambda x:(x.bit_count(),x)):
        if not any((m & v)==v for v in out):
            out.append(m)
    return tuple(sorted(out))

pieces = {n:geometry(n) for n in (4,6)}
assert [len(pieces[n][0]) for n in (4,6)] == [272,68742]
witness = {(t,m):(0,(),()) for t,m in full.items()}
A = {t:(m,) for t,m in full.items()}

def compose(n, A):
    rows,fb = pieces[n]
    parents = {t:[(1<<h,b) for h,b in enumerate(fb[0]) if m>>h & 1]
               for t,m in full.items()}
    allow = [{t:tuple((m,sum(b for h,b in enumerate(face) if m>>h & 1))
                      for m in masks) for t,masks in A.items()} for face in fb[1:]]
    counts = {t:Counter() for t in full}
    for d,ts,colors in rows:
        t = ts[0]
        variable = []
        for j,u in enumerate(ts[1:]):
            opts = allow[j][u]
            if len(opts)>1:
                variable.append((j,opts))
            elif opts[0][0]!=full[u]:
                colors &= opts[0][1]
        for choice in product(*(opts for _,opts in variable)):
            possible = colors
            for _,b in choice:
                possible &= b
            m = sum(bit for bit,b in parents[t] if possible & b)
            counts[t][m] += 1
            if (t,m) not in witness:
                child = [(u,A[u][0]) for u in ts[1:]]
                for (j,_),(v,_) in zip(variable,choice):
                    child[j] = (ts[j+1],v)
                witness[t,m] = (n,tuple(x+1 for x in d),tuple(child))
    return counts

print("orbit numbering:",sigs,flush=True)
for depth in range(1,21):
    H = {n:compose(n,A) for n in (4,6)}
    if depth==1:
        meet = Counter()
        for hist in H[6].values():
            for m,c in hist.items():
                for v,b in hist.items():
                    meet[(m & v).bit_count()] += c*b
        print("bare oct ordered pair intersection histogram:",sorted(meet.items()),
              "total",sum(meet.values()),flush=True)
    B = {t:minima((*A[t],*H[4][t],*H[6][t])) for t in A}
    print("depth",depth,"compositions",[sum(sum(h.values()) for h in H[n].values())
                                        for n in (4,6)],
          "distinct projections",[sum(map(len,H[n].values())) for n in (4,6)],
          "minimal masks",sum(map(len,B.values())),
          "elapsed",round(monotonic()-start,1),flush=True)
    print("changed:",{decode(t):B[t] for t in B if B[t]!=A[t]},flush=True)
    if any(0 in ms for ms in B.values()):
        root = next((t,0) for t,ms in B.items() if 0 in ms)
        used = {}
        def unpack(key):
            if key not in used:
                n,d,child = witness[key]
                used[key] = (n,d,child)
                for c in child:
                    unpack(c)
        unpack(root)
        print("EMPTY root and witness DAG (edge order lexicographic):",root,used,flush=True)
        break
    if B==A:
        print("SATURATED",flush=True)
        break
    A = B
else:
    print("depth cap, not certified saturated",flush=True)

print("final antichains:",[(decode(t),B[t]) for t in sorted(B)])
print("ordered minimal pair intersection histogram:",
      sorted(Counter((a&b).bit_count() for ms in B.values()
                     for a,b in product(ms, repeat=2)).items()))
```
