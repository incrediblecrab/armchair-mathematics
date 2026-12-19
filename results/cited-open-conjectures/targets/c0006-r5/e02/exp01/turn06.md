```python
from itertools import combinations
from time import monotonic
import numpy as np
from scipy.sparse.csgraph import shortest_path

start = monotonic()
oldedges = list(combinations(range(27), 2))
m = len(oldedges)
bit = [1 << t for t in range(m)] + [0]
universe = (1 << m) - 1
eid = np.full((27,27), m, dtype=np.int16)
old = np.triu(np.ones((27,27), dtype=np.int64), 5)
for i,js in {1:(25,26),2:(7,8),3:(8,),4:(6,7,8,25,26),
             5:(6,7,8,9,25,26),21:(25,27),22:(25,26,27),23:(25,26)}.items():
    for j in js:
        old[i-1,j-1] ^= 1
for t,(i,j) in enumerate(oldedges):
    eid[i,j] = eid[j,i] = t
oldvec = np.array([old[i,j] for i,j in oldedges]+[0], dtype=np.uint8)
Z = np.array(list(combinations(range(27),5)), dtype=np.int16)
cycle = [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5)]
path = [(0,5),(1,5),(1,4),(2,4),(2,3)]
U = np.triu(np.ones_like(old), 1)
W = 54

def old_conflict(r):
    # Return the edge variables of a violated original clause, or None.
    powers = [r, r @ r]
    powers += [powers[1] @ r, powers[1] @ powers[1]]
    h = np.argwhere((powers[3] @ r)*r)
    if len(h):
        i,f = map(int,h[0])
        row = [eid[i,f]]
        for k in (3,2,1,0):
            j = int(np.flatnonzero(r[i]*powers[k][:,f])[0])
            row.append(eid[i,j])
            i = j
        row.append(eid[i,f])
        return sum(bit[t] for t in row)
    b = U-r
    q = [b]
    for _ in range(2):
        q.append(b*(q[-1].cumsum(1)-q[-1]))
        q.append(b*(q[-1][::-1].cumsum(0)[::-1]-q[-1]))
    h = np.argwhere(q[-1])
    if not len(h):
        return None
    i,j = map(int,h[0])
    row = [eid[i,j]]
    for t in (3,2,1,0):
        if t%2:
            i += 1+int(np.flatnonzero(q[t][i+1:,j])[0])
        else:
            j = int(np.flatnonzero(q[t][i,:j])[0])
        row.append(eid[i,j])
    return sum(bit[t] for t in row)

assert old_conflict(old) is None

def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little"),"little")

class Star:
    def __init__(self,p):
        role = (Z<p).sum(1)
        guards, lit1, lit2, offsets = [],[],[],[]
        for h in range(6):
            z = Z[role==h]
            if not len(z):
                continue
            for pairs,pos in ((cycle,0),(path,1)):
                other = [s for u,v in pairs if h in (u,v) for s in (u,v) if s!=h]
                inside = [(u-int(u>h),v-int(v>h)) for u,v in pairs if h not in (u,v)]
                g = np.full((len(z),4),m,dtype=np.int16)
                for k,(u,v) in enumerate(inside):
                    g[:,k] = eid[z[:,u],z[:,v]]
                guards.append(g)
                offsets.append(np.full(len(z),0 if pos else 8-len(inside),dtype=np.uint8))
                lit1.append(2*z[:,other[0]-int(other[0]>h)]+pos)
                lit2.append(2*z[:,other[-1]-int(other[-1]>h)]+pos)
        self.G = np.concatenate(guards)
        a,b = np.concatenate(lit1),np.concatenate(lit2)
        self.k1,self.k2 = (a^1)*W+b,(b^1)*W+a
        L = len(a)
        assert L == 161460 and L + 2*296010 == 753480
        self.nbyte = (L+7)//8
        self.full = (1<<L)-1
        counts = oldvec[self.G].sum(1,dtype=np.uint8)+np.concatenate(offsets)
        self.root = tuple(pack((counts>>j)&1) for j in range(3))
        raw = np.zeros((m+1,self.nbyte),dtype=np.uint8)
        q = np.arange(L,dtype=np.int32)
        one = np.left_shift(np.uint8(1),(q&7).astype(np.uint8))
        for t in range(4):
            np.bitwise_or.at(raw,(self.G[:,t],q>>3),one)
        self.inc = [int.from_bytes(row,"little") for row in raw[:m]]

    def separate(self,changed):
        b0,b1,b2 = self.root
        rest = changed
        while rest:
            lo = rest & -rest
            t = lo.bit_length()-1
            rest ^= lo
            hit = self.inc[t]
            c = hit & (~b0 if oldvec[t] else b0)
            d = c & (~b1 if oldvec[t] else b1)
            b0,b1,b2 = b0^hit,b1^c,b2^d
        active = self.full ^ (b0|b1|b2)
        hh = np.flatnonzero(np.unpackbits(
            np.frombuffer(active.to_bytes(self.nbyte,"little"),dtype=np.uint8),
            bitorder="little"))
        source = np.full(W*W,-1,dtype=np.int32)
        source[self.k1[hh]] = hh
        source[self.k2[hh]] = hh
        dist,pre = shortest_path((source>=0).reshape(W,W),method="FW",directed=True,
                                 unweighted=True,return_predecessors=True)
        reach = np.isfinite(dist)
        bad = np.flatnonzero(np.diag(reach[::2,1::2]) & np.diag(reach[1::2,::2]))
        if not len(bad):
            chosen = np.zeros(W,dtype=bool)
            for i in range(27):
                if chosen[2*i:2*i+2].any():
                    continue
                a = chosen | reach[2*i]
                if (a[::2]&a[1::2]).any():
                    a = chosen | reach[2*i+1]
                assert not (a[::2]&a[1::2]).any()
                chosen = a
            assert np.all(chosen[::2]^chosen[1::2])
            return [], chosen[1::2]
        cuts = set()
        for v in bad:
            rows = set()
            for s,t in ((2*v,2*v+1),(2*v+1,2*v)):
                while t!=s:
                    u = int(pre[s,t])
                    assert u>=0
                    row = int(source[u*W+t])
                    assert row>=0 and u*W+t in (self.k1[row],self.k2[row])
                    rows.add(row)
                    t = u
            mask = 0
            for ix in self.G[list(rows)].ravel():
                mask |= bit[ix]
            assert mask
            cuts.add(mask)
        return cuts,None

def certificate(p,r,star):
    red = set()
    for i,j in combinations(range(28),2):
        if i==p:
            val = star[j-1]
        elif j==p:
            val = star[i]
        else:
            val = r[i-int(i>p),j-int(j>p)]
        if val:
            red.add((i+1,j+1))
    mc = ap = total = 0
    for a,b,c,d,e,f in combinations(range(1,29),6):
        total += 1
        mc += all(z in red for z in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
        ap += all(z not in red for z in ((a,f),(b,f),(b,e),(c,e),(c,d)))
    assert (total,mc,ap)==(376740,0,0)
    print("RED =",sorted(red),flush=True)
    print("independent certificate",(total,mc,ap),flush=True)

class Wall(Exception): pass
class Found(Exception): pass

def run(p,deadline):
    star = Star(p)
    r = old.copy()
    cuts = []
    seen = set()
    nodes = splits = 0
    def add(mask,changed):
        cl = (mask & ~changed,mask & changed)
        if cl not in seen:
            seen.add(cl)
            cuts.append(cl)
    def dfs(left,free,changed):
        nonlocal nodes,splits
        nodes += 1
        if nodes%32==0 and monotonic()>deadline:
            raise Wall
        branch = None
        packed = union = 0
        # A learned cut is an implicate on old edges only. Pack disjoint
        # necessary repair sets; no inserted edge is charged to the radius.
        for pos,neg in reversed(cuts):
            if changed&pos or changed&neg!=neg:
                continue
            repair = pos & free
            if not repair:
                return
            if not repair&union:
                union |= repair
                packed += 1
                if packed>left:
                    return
            if branch is None or repair.bit_count()<branch.bit_count():
                branch = repair
        if branch is None:
            mask = old_conflict(r)
            if mask is not None:
                rows = (mask,)
            else:
                splits += 1
                rows, model = star.separate(changed)
                if model is not None:
                    certificate(p,r,model)
                    raise Found
            for mask in rows:
                add(mask,changed)
            branch = min((mask & free for mask in rows),key=int.bit_count)
        if not left:
            return
        while branch:
            b = branch & -branch
            branch ^= b
            free ^= b
            i,j = oldedges[b.bit_length()-1]
            r[i,j] ^= 1
            dfs(left-1,free,changed|b)
            r[i,j] ^= 1
    proved = -1
    try:
        # This is an unrestricted SAT search: eventually all 351 old variables
        # can disagree with the phase, and the 27 incident variables are solved
        # exactly by implications at every trial, at no discrepancy cost.
        for radius in range(m+1):
            dfs(radius,universe,0)
            proved = radius
    except Wall:
        pass
    return proved,nodes,splits,len(seen)

bounds = []
try:
    for p in range(28):
        deadline = min(start+273,monotonic()+9.1)
        if monotonic()>=deadline:
            break
        res = run(p,deadline)
        bounds.append(res[0])
        print("insertion position",p+1,
              "(old-edge radius exhausted, nodes, implication checks, learned cuts)",
              res,flush=True)
    print("exhausted radii by insertion position:",bounds)
    if len(bounds)==28:
        print("any avoiding colouring, after deleting ANY vertex and relabelling",
              "in order, must differ from the 27-witness on at least",
              min(bounds)+1,"of the surviving edges")
    print("No global UNSAT conclusion from incomplete discrepancy search.")
except Found:
    pass
```
