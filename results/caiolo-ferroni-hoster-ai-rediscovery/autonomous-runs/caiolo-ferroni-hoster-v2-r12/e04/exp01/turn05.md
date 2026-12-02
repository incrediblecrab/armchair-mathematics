```python
import itertools, time
from functools import cache
from collections import Counter
import numpy as np

start = time.monotonic()
ALL = 32767

def sub(m):
    t = 0
    while True:
        yield t
        if t == m: break
        t = (t-m) & m

def basis(m):
    span, piv = [0], 0
    while m:
        z = m & -m
        m ^= z
        b = z.bit_length()
        if b not in span:
            piv |= z
            span += [v^b for v in span]
    return piv

pv = [basis(m) for m in range(32768)]
rk = [m.bit_count() for m in pv]
lin = [sum(1<<(j-1) for j in range(1,16) if (t&j).bit_count()%2) for t in range(16)]

perms = []
for p in itertools.permutations(range(1,16),4):
    a = [0]
    for v in p:
        if v in a: break
        a += [v^w for w in a]
    else: perms.append(a[1:])
p = np.array(perms,dtype=np.uint16)
assert len(p)==20160
def tab(cols):
    t = np.zeros((len(p),1<<cols.shape[1]),np.uint16)
    for i,c in enumerate(cols.T):
        n = 1<<i
        t[:,n:2*n] = t[:,:n] | c[:,None]
    return t
one = np.left_shift(np.uint16(1),p-1)
lo,hi = tab(one[:,:8]),tab(one[:,8:])
def act(g,m): return lo[g,m&255] | hi[g,m>>8]

def reps(g,domain):
    seen = set()
    for m in sub(domain):
        if m in seen: continue
        z = act(g,m)
        seen.update(map(int,np.unique(z)))
        yield m,g[z==m]

def row_actions(D,g):
    f = D ^ pv[D]
    raw = list(sub(f))
    K = len(raw)
    tocode = {z:i for i,z in enumerate(raw)}
    correction = {v & pv[D]:v & D for v in lin}
    perm = np.zeros((len(g),K),np.uint16)
    for i in range(f.bit_count()):
        n = 1<<i
        z = act(g,raw[n])
        lut = {int(v):tocode[int(v)^correction[int(v)&pv[D]]] for v in np.unique(z)}
        col = np.array([lut[int(v)] for v in z],np.uint16)
        perm[:,n:2*n] = perm[:,:n] ^ col[:,None]
    return raw,perm

def plane_reps(D,g):
    raw,p = row_actions(D,g)
    K = len(raw)
    seen = np.zeros((K,K),np.bool_)
    vfull = np.arange(K,dtype=np.int32)
    for u in range(1,K):
        # The three nonzero row vectors have unique order u < v < u^v.
        for vv in vfull[(vfull>u)&(vfull<(vfull^u))]:
            v = int(vv)
            if seen[u,v]: continue
            x,y = p[:,u],p[:,v]
            z = x^y
            a = np.minimum(np.minimum(x,y),z)
            b = a ^ np.maximum(np.maximum(x,y),z)
            seen[a,b] = True
            same = (a==u)&(b==v)
            yield raw[u],raw[v],g[same]
    assert int(seen.sum())==(K-1)*(K-2)//6

h,lab,planes,base = Counter(),Counter(),Counter(),Counter()
total_direct = 0
max_orbs = (0,None)
for D,g in reps(np.arange(20160),ALL):
    if not D or D==ALL: continue
    n = D.bit_count()-rk[D]
    if n<2: continue
    eligible = sum(1 for A in sub(ALL^D) if A and rk[A|D]==4)
    total_direct += (20160//len(g))*eligible*((2**n-1)*(2**n-2)//6)
    for a,b,gs in plane_reps(D,g):
        planes[n] += 1
        nc = 0
        for A,final in reps(gs,ALL^D):
            if not A or rk[A|D]!=4: continue
            nc += 1
            lab[n] += 20160//len(final)
        h[n] += nc
        if nc>max_orbs[0]: max_orbs=(nc,(hex(D),hex(a),hex(b)))
    for A,gs in reps(g,ALL^D):
        if A and rk[A|D]==4: base[n]+=1

print("Rank-two census: normalize rows on the greedy thin-column basis, quotient by GL(2,2) and GL(4,2).")
print("nullity, eligible coloring orbits, thin-plane orbits before thick coloring, final orbits, labelled plane classes")
for n in sorted(h): print(n,base[n],planes[n],h[n],lab[n])
print("TOTAL",sum(base.values()),sum(planes.values()),sum(h.values()),sum(lab.values()))
print("independent labelled count",total_direct,"maximum thick-color orbits per thin plane",max_orbs)
assert sum(lab.values())==total_direct
print("seconds",round(time.monotonic()-start,2))
```
