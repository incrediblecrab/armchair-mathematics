```python
from math import comb
from time import monotonic
from collections import Counter
import numpy as np

start = monotonic()
def S(d,k):
    return sum(comb(d,j) for j in range(k+1))
def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b
def packed(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")

H = 11
pc = np.array([u.bit_count() for u in range(2048)],dtype=np.int8)
words = np.arange(2048)
ht = np.zeros((2048,2048),dtype=np.int8)
for h in range(1,12):
    f = pc[words & (2**h-1)]
    np.maximum(ht,f[:,None]+f[None,:]-h,out=ht)

def solve(p,q,seconds):
    deadline = monotonic()+seconds
    P = 2*max(S(p+2*i,i)*S(q+2*(5-i),5-i) for i in range(6))
    prof = [(a,u,b) for j in range(5) for a in range(j+1) for b in [j-a]
            if a<=p and b<=q for u in range(2048)
            if ht[u,u]>=max(2*a,2*(int(pc[u])+b)-11)]
    A,U,B = np.array(prof,dtype=np.int16).T
    R = pc[U]+B
    def conflict(v,ix):
        return ht[U[v],U[ix]] < np.maximum(A[v]+A[ix],R[v]+R[ix]-11)
    groups = {}
    ix = np.arange(len(prof))
    for v in ix:
        groups.setdefault(np.packbits(conflict(v,ix)).tobytes(),[]).append(int(v))
    members = list(groups.values())
    rep = np.array([g[0] for g in members])
    E = np.array([conflict(v,rep) for v in rep])
    assert np.array_equal(E,E.T) and not E.diagonal().any()
    adj = [packed(row) for row in E]
    initial = {v:sum(comb(p,prof[j][0])*comb(q,prof[j][2]) for j in g)
               for v,g in enumerate(members)}
    stats = Counter()
    leaves = []
    rng = np.random.default_rng(51511+p)

    # Every reduction preserves the exact maximum (up to the returned offset).
    def reduce(w):
        mask = sum(1<<v for v in w)
        off = 0
        while w:
            before = len(w)
            twins = {}
            for v in list(w):
                n = adj[v]&mask
                if not n:
                    off += w.pop(v)
                    mask ^= 1<<v
                elif n in twins:
                    u = twins[n]
                    w[u] += w.pop(v)
                    mask ^= 1<<v
                else:
                    twins[n] = v
            # Recompute after twin merges. If N(v) is a clique, an optimum
            # either takes v or replaces it with exactly one neighbor.
            for v in sorted(w,key=lambda u:(adj[u]&mask).bit_count()):
                if v not in w:
                    continue
                n = adj[v]&mask
                if n.bit_count()>70:
                    continue
                nb = list(bits(n))
                if all(n & ~(adj[u]|(1<<u))==0 for u in nb):
                    t = w.pop(v)
                    off += t
                    mask ^= 1<<v
                    for u in nb:
                        if w[u]<=t:
                            del w[u]
                            mask ^= 1<<u
                        else:
                            w[u] -= t
                elif sum(w[u] for u in nb)<=w[v]:
                    off += w.pop(v)
                    mask ^= 1<<v
                    for u in nb:
                        del w[u]
                        mask ^= 1<<u
            if len(w)==before:
                break
        return off,mask

    def cover(order,w):
        idx = np.array(order)
        er = [int.from_bytes(row.tobytes(),"little") for row in
              np.packbits(E[np.ix_(idx,idx)],axis=1,bitorder="little")]
        res = [w[v] for v in order]
        avail = (1<<len(order))-1
        cert = []
        cost = 0
        while avail:
            cand,cl = avail,[]
            while cand:
                b = cand&-cand
                j = b.bit_length()-1
                cl.append(j)
                cand &= er[j]
            d = min(res[j] for j in cl)
            cost += d
            cm = 0
            for j in cl:
                v = order[j]
                assert cm & ~adj[v]==0
                cm |= 1<<v
                res[j] -= d
                if not res[j]:
                    avail ^= 1<<j
            cert.append((cm,d))
        assert not any(res)
        return cost,cert

    def prove(w,limit,path=()):
        if monotonic()>deadline:
            return False
        stats["nodes"] += 1
        off,mask = reduce(w)
        limit -= off
        if sum(w.values())<=limit:
            stats["trivial leaves"] += 1
            return True
        if limit<0 or not w:
            print("reduced branch above target; requires witness reconstruction:",p,q,path,limit,flush=True)
            return False
        ids = np.array(sorted(w))
        wi = np.array([w[int(v)] for v in ids])
        local = E[np.ix_(ids,ids)]
        deg = local.sum(axis=1)
        mass = local@wi
        base = np.array([(deg+1)/wi,(mass+1)/wi,(deg+1)/wi**.75,
                         (mass+1)/wi**1.5,np.sqrt((mass+1)*(deg+1))/wi])
        attempts = 20 if not path else 7
        best = sum(w.values())+1
        for k in range(attempts):
            score = base[k%len(base)]
            if k>=len(base):
                score = np.log(score)+rng.uniform(-1,1,len(ids))*[.025,.10,.25][k%3]
            order = ids[np.argsort(score,kind="stable")].tolist()
            ub,cert = cover(order,w)
            if ub<best:
                best,winning = ub,cert
            if ub<=limit:
                stats["cover leaves"] += 1
                if len(leaves)<16:
                    leaves.append((path,off,ub,limit))
                return True
        if len(path)<2:
            print("branch",p,q,path,"vertices",len(w),"offset",off,
                  "residual limit/bound",limit,best,flush=True)
        if monotonic()>deadline:
            return False
        # Maximality: if v is absent, any u with N(v) subset N(u) must
        # also be absent (otherwise v could be added). In the other branch
        # exclude N(v). Rank pivots by the loss in the verified cover.
        singles = {c.bit_length()-1:d for c,d in winning if c.bit_count()==1}
        sg = np.array([singles.get(int(v),0) for v in ids])
        harm = local@sg
        pool = set(np.argsort(-harm)[:45].tolist())
        pool.update(np.argsort(-(wi/(deg+1)**.65))[:45].tolist())
        pool.update(rng.choice(len(ids),min(160,len(ids)),replace=False).tolist())
        ns = [(v,adj[v]&mask) for v in w]
        choice = None
        for j in sorted(pool):
            v = int(ids[j])
            n = adj[v]&mask
            drop = sum(1<<u for u,nu in ns if n & ~nu==0)
            gain0 = sum(d for c,d in winning if not (c & ~drop))
            gain1 = sum(d for c,d in winning if not (c & ~n))
            key = (min(gain0,gain1),min(best-limit,gain0)+min(best-limit,gain1),
                   min(drop.bit_count(),n.bit_count()),gain0+gain1)
            if choice is None or key>choice[0]:
                choice = (key,v,drop,n,gain0,gain1)
            if min(gain0,gain1)>=best-limit:
                break
        _,v,drop,n,g0,g1 = choice
        if len(path)<2:
            print("pivot",v,"excluded in no/yes",drop.bit_count(),n.bit_count(),
                  "projected gaps",best-g0-limit,best-g1-limit,flush=True)
        for banned,gain,tag in [(drop,g0,-v-1),(n,g1,v+1)]:
            if best-gain<=limit:
                stats["projected leaves"] += 1
                continue
            if not prove({u:t for u,t in w.items() if not (banned>>u)&1},
                         limit,path+(tag,)):
                return False
        return True

    print("case",p,q,"P",P,"positive profiles/local quotient",len(prof),len(rep),flush=True)
    ok = prove(initial,P)
    print("RESULT",p,q,"proved upper <= P:",ok,"stats:",dict(stats),
          "sample leaves (signed pivot path, local offset, cover, residual limit):",leaves,
          "elapsed",round(monotonic()-start,2),flush=True)

solve(2,2,133)
solve(3,3,133)
```
