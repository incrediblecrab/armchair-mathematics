```python
from itertools import product, combinations
from functools import cache
from collections import defaultdict, Counter
from math import comb
import numpy as np
from pysat.solvers import Minisat22, Glucose4

# Same cyclic red packets, but now also allow the host-order cut strictly
# INSIDE any packet. A rotation is not a symmetry of the red target.
O = ((0,4,1,3,2), (4,0,3,1,2))
K = (2,3,4)

def audit(V, blue, b):
    E = [[blue(v,w) for w in V] for v in V]
    n = len(V)
    r = [0,0]
    for s in combinations(range(n),5):
        for j,o in enumerate(O):
            r[j] += not any(E[s[x]][s[y]] for x,y in zip(o,o[1:]))
    cycles = 0
    for s in combinations(range(n),b):
        cycles += E[s[0]][s[-1]] and all(E[x][y] for x,y in zip(s,s[1:]))
    return n, sum(E[i][j] for i,j in combinations(range(n),2)), *r, cycles

# Independently audit the sharp lower word by direct perimeter enumeration.
w = [(1,0,0)] + [(1,1,2,2)]*5 + [(2,1)]
sites = [s + (0 if h == 0 else 4*h-1) for h,row in enumerate(w) for s in row]
low = audit(sites,lambda x,y:min(abs(x-y),27-abs(x-y)) > 3,7)
print("lower word: n, blue edges, red F, red R, blue C7:", low,
      "subsets tested:", comb(25,5),comb(25,7),flush=True)
assert low[0] == 25 and low[2:] == (0,0,0)

def minimal(xs):
    xs = set(map(int,xs))
    out = []
    for x in sorted(xs,key=lambda y:(y.bit_count(),y)):
        if not any((x&y)==y for y in out):
            out.append(x)
    return tuple(sorted(out))

@cache
def interfaces(k,l):
    full = sum(1<<(4*i+j) for i in range(k) for j in range(l))
    Z = np.arange(65536,dtype=np.uint16)
    Z = Z[(Z & (65535^full)) == 0]
    for s in combinations(range(k+l),5):
        for o in O:
            mask = 0
            for u,v in zip(o,o[1:]):
                i,j = sorted((s[u],s[v]))
                if i < k <= j:
                    mask |= 1<<(4*i+j-k)
            Z = Z[(Z & mask) != 0]
    return minimal(Z)

@cache
def rows(q):
    return tuple(sum(0 for _ in ()) | rowunion(q,s) for s in range(16))

def rowunion(q,s):
    z = 0
    for i in range(4):
        if s & (1<<i):
            z |= (q>>(4*i)) & 15
    return z

def mul(p,q):
    u = rows(q)
    return u[p&15] | u[(p>>4)&15]<<4 | u[(p>>8)&15]<<8 | u[p>>12]<<12

def step(H):
    T = defaultdict(set)
    for (k,i,d), ps in H.items():
        for l in K:
            e = d+4-l
            if e <= 2:
                for q in interfaces(i,l):
                    T[k,l,e].update(mul(p,q) for p in ps)
    return {key:minimal(val) for key,val in T.items() if val}

history = [None,{(k,k,4-k):(sum(1<<(5*i) for i in range(k)),) for k in K}]
for m in range(2,12):
    history.append(step(history[-1]))
    if history[-1] == history[-2]:
        fixed = m-1
        break
else:
    raise RuntimeError("no fixed point")
print("center antichains fixed from length",fixed,flush=True)

def H(m):
    return history[min(m,fixed)]

def recover(m,k,l,d,B):
    if m == 1:
        assert k==l and d==4-k and B==sum(1<<(5*i) for i in range(k))
        return [k],[]
    prev = d-4+l
    for i in K:
        for p in H(m-1).get((k,i,prev),()):
            for q in interfaces(i,l):
                if mul(p,q)==B:
                    lens,masks = recover(m-1,k,i,prev,p)
                    return lens+[l],masks+[q]
    raise RuntimeError("unreachable relation")

# D is split; host order is D[:cut], S, V, ..., U, Y, D[cut:].
# The center path relation B runs from V through all center packets to U.
# Only four interfaces remain unknown: D->S, S->V, U->Y, Y->D.
def edgevar(h,i,j):
    return 1+16*h+4*i+j

@cache
def endpoint_cnf(k,s,v,u,y,cut):
    sizes = [k,s,v,u,y]
    ring = [(0,1),(1,2),(3,4),(4,0)]
    P = [[(h,i) for i in range(a)] for h,a in enumerate(sizes)]
    window = P[0][:cut]+P[1]+P[2]+P[3]+P[4]+P[0][cut:]
    E = {}
    for h,(a,b) in enumerate(ring):
        for _,i in P[a]:
            for _,j in P[b]:
                E[(a,i),(b,j)] = E[(b,j),(a,i)] = edgevar(h,i,j)
    # 0 = fixed red, -1 = fixed blue.
    e = [[0 if a==b else E.get(((a,i),(b,j)),-1) for b,j in window]
         for a,i in window]
    hit = set()
    for a,b,c,d,z in combinations(range(len(window)),5):
        for t in ((e[a][z],e[z][b],e[b][d],e[d][c]),
                  (e[z][a],e[a][d],e[d][b],e[b][c])):
            if -1 not in t:
                hit.add(tuple(sorted(set(t)-{0})))
    clauses = [list(t) for t in hit
               if not any(t[:i]+t[i+1:] in hit for i in range(len(t)))]
    for i,j in product(range(k),range(v)):
        L = 65+4*i+j
        for g in range(s):
            clauses.append([-edgevar(0,i,g),-edgevar(1,g,j),L])
    for h,i in product(range(u),range(k)):
        R = 81+4*h+i
        for g in range(y):
            clauses.append([-edgevar(2,h,g),-edgevar(3,g,i),R])
    for i,j,h in product(range(k),range(v),range(u)):
        clauses.append([-(97+4*j+h),-(65+4*i+j),-(81+4*h+i)])
    return clauses

def test(b):
    m = b-3
    stats = Counter()
    for k,s,v,u,y in product(K,repeat=5):
        d = 2-(4-k)-(4-s)-(4-y)
        Ps = H(m).get((v,u,d),())
        if not Ps:
            continue
        for cut in range(1,k):
            cnf = endpoint_cnf(k,s,v,u,y,cut)
            stats["layouts"] += 1
            with Minisat22(bootstrap_with=cnf) as ms, Glucose4(bootstrap_with=cnf) as gl:
                for B in Ps:
                    assume = [97+t for t in range(16) if B & (1<<t)]
                    sat = ms.solve(assumptions=assume)
                    assert sat == gl.solve(assumptions=assume)
                    stats["relations"] += 1
                    if not sat:
                        continue
                    model = set(ms.get_model())
                    outer = [sum(1<<(4*i+j) for i in range(a) for j in range(z)
                                 if edgevar(h,i,j) in model)
                             for h,(a,z) in enumerate(((k,s),(s,v),(u,y),(y,k)))]
                    center,masks = recover(m,v,u,d,B)
                    lens = [k,s,*center,y]
                    masks = [*outer[:2],*masks,*outer[2:]]
                    assert len(lens)==len(masks)==b and sum(lens)==4*b-2
                    return stats,(lens,cut,masks)
    return stats,None

def audit_split(b,found):
    lens,cut,masks = found
    packets = [[(h,i) for i in range(k)] for h,k in enumerate(lens)]
    V = packets[0][:cut]+sum(packets[1:],[])+packets[0][cut:]
    def blue(a,c):
        h,i = a
        g,j = c
        if h==g:
            return False
        if (g+1)%b==h:
            h,i,g,j = g,j,h,i
        return (h+1)%b!=g or bool(masks[h] & (1<<(4*i+j)))
    return audit(V,blue,b)

for b in range(7,max(7,fixed+3)+1):
    stats,found = test(b)
    print("b, target, inside-cut layouts, center relations, survivor:",
          b,4*b-2,stats["layouts"],stats["relations"],found,flush=True)
    if found:
        cert = audit_split(b,found)
        print("split-packet full certificate:",cert,flush=True)
        assert cert[2:]==(0,0,0)
        break
else:
    print("Every interior cut excluded at target for all b>=7; "
          "the endpoint CNFs do not depend on b once the center transfer stabilizes.")
```
