```python
import math
import time
from collections import Counter
from fractions import Fraction as F

import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(63017)

def tree(t):
    if t == 0:
        return 1, {1: F(1)}
    l,p = tree(t[0])
    r,q = tree(t[1])
    z = 1 << (l+r)
    w = {}
    for h,v in p.items():
        w[h] = w[h|z] = v/2
    for h,v in q.items():
        w[h<<l] = v/2
        w[(h<<l)|z] = -v/2
    return l+r+1,w

def cyclic(ks):
    n = sum(ks)
    offs = np.cumsum((0,)+ks[:-1]).tolist()
    a = [((1<<k)-1)<<o for k,o in zip(ks,offs)]
    w = Counter({0:F(1)})
    for i,k in enumerate(ks):
        j = (i+1)%3
        t = a[i]
        while True:
            p = F((-1)**t.bit_count(),1<<k)
            s = a[j]
            while True:
                q = int(s==0)-F(1+(-1)**s.bit_count(),1<<ks[j])
                w[t|s] -= 2*p*q
                if not s: break
                s = (s-1)&a[j]
            if not t: break
            t = (t-1)&a[i]
    return n+1,{t if t.bit_count()%2 else t|(1<<n):v for t,v in w.items() if v}

def fold(inst,r,sg):
    # Restrict to chi_r=sg. Colliding coefficients must be added WITH signs.
    n,w = inst
    bit = r & -r
    p = Counter()
    for s,v in w.items():
        if s&bit:
            s ^= r
            v *= sg
        p[(s&(bit-1))|((s>>1)&~(bit-1))] += v
    return n-1,{s:v for s,v in p.items() if v}

def search(name, inst, budget, do_folds):
    start = time.monotonic()
    stop = start+budget
    n0,p0 = inst
    stats = Counter()
    best = (-1,None)
    win = None

    def pivots(sub, tag, until):
        nonlocal best,win
        n,p = sub
        if 0 in p or not p: return
        assert sum(v*v for v in p.values())==1
        den = math.lcm(*(v.denominator for v in p.values()))
        orig = np.array(list(p),dtype=np.int64)
        cf = np.array([int(abs(v)*den) for v in p.values()],dtype=np.int64)
        eye = 1<<np.arange(n)
        b0 = np.array([int(abs(p.get(int(e),0))*den) for e in eye])
        seen = set()
        local = 0

        def check(t,b,base):
            nonlocal best,local,win
            M = ((t[:,None]&eye)!=0).astype(float)
            B = b/den
            sol = minimize(lambda u:-B@u,np.full(n,1/math.sqrt(n)),jac=lambda u:-B,
                bounds=[(0,1)]*n,constraints=[dict(type="ineq",fun=lambda u:1-M@(u*u),
                jac=lambda u:-2*M*u)],method="SLSQP",
                options={"ftol":1e-12,"maxiter":120})
            u = np.maximum(0,np.rint(10**6*sol.x)).astype(np.int64)
            load = int(max(M.astype(np.int64)@(u*u)))
            if not load: return
            num = int(b@u)
            val = num/(den*math.sqrt(load))
            local = max(local,val)
            rec = (tag,base.tolist(),b.tolist(),u.tolist(),num,den,load)
            if val>best[0]: best = val,rec
            if num*num>den*den*load: win = rec
            stats["polished"] += 1

        def score(t,b):
            M = ((t[:,:,None]&eye)!=0).astype(float)
            B = b/den
            z = np.arange(len(t))
            c = np.maximum(M.mean(axis=1),1e-8)
            out = np.zeros(len(t))
            for j in range(20):
                u = B/c
                loads = (M@(u*u)[:,:,None])[:,:,0]
                s = loads.argmax(axis=1)
                out = np.maximum(out,(B*u).sum(axis=1)/np.sqrt(np.maximum(1e-20,loads[z,s])))
                rate = 2/(5+j)
                c = np.maximum((1-rate)*c+rate*M[z,s],1e-8)
            return out

        check(orig,b0,eye)
        pool = [(orig,b0,eye)]
        epochs = 0
        while time.monotonic()<until and not win:
            nxt = []
            for t,b,base in pool:
                j,s = np.nonzero((t[None,:]&eye[:,None])!=0)
                keep = t[s]!=eye[j]
                j,s = j[keep],s[keep]
                if len(j)>180:
                    prob = .15+cf[s]/cf.max()
                    take = rng.choice(len(j),180,replace=False,p=prob/prob.sum())
                    j,s = j[take],s[take]
                if not len(j): continue
                bases = np.tile(base,(len(j),1))
                bases[np.arange(len(j)),j] = orig[s]
                new = []
                for h,key in enumerate(np.sort(bases,axis=1).tolist()):
                    key = tuple(key)
                    if key not in seen:
                        seen.add(key)
                        new.append(h)
                if not new: continue
                j,s,bases = j[new],s[new],bases[new]
                bs = np.tile(b,(len(j),1))
                bs[np.arange(len(j)),j] = cf[s]
                ts = t[None,:]^(((t[None,:]&eye[j,None])!=0)*(t[s]^eye[j])[:,None])
                val = np.concatenate([score(ts[k:k+40],bs[k:k+40]) for k in range(0,len(ts),40)])
                h = int(np.argmax(val))
                if val[h]>local-.004:
                    check(ts[h],bs[h],bases[h])
                rank = val+rng.uniform(0,.065,len(ts))
                for h in np.argsort(rank)[-5:]:
                    nxt.append((rank[h],ts[h],bs[h],bases[h]))
                if time.monotonic()>=until or win: break
            nxt.sort(key=lambda t:-t[0])
            pool = [t[1:] for t in nxt[:6]]
            epochs += 1
            if not pool or epochs%6==0:
                t,b,base = orig.copy(),b0.copy(),eye.copy()
                for _ in range(int(rng.integers(1,n+1))):
                    j = int(rng.integers(n))
                    avail = np.flatnonzero(t&eye[j])
                    if not len(avail): continue
                    s = int(rng.choice(avail))
                    t = t^(((t&eye[j])!=0)*(t[s]^eye[j]))
                    b[j],base[j] = cf[s],orig[s]
                pool.append((t,b,base))
        stats["distinct bases across seeds"] += len(seen)
        stats["seeds"] += 1

    pivots(inst,(),start+budget*(.56 if do_folds else 1))
    if do_folds and not win:
        # Keep folds that give the largest feasible pre-pivot score, plus
        # some random folds. An even relation preserves odd gadgets' balance.
        cand = []
        sigs = set()
        for r in range(1,1<<n0):
            if r.bit_count() not in (2,4) or r in p0: continue
            for sg in (-1,1):
                n,p = fold(inst,r,sg)
                if 0 in p: continue
                sing = [float(abs(p.get(1<<j,0))) for j in range(n)]
                d = max(int(s).bit_count() for s in p)
                sig = (tuple(sorted(sing)),tuple(sorted(Counter(
                    (abs(v),int(s).bit_count()) for s,v in p.items()).items())))
                if sig in sigs: continue
                sigs.add(sig)
                cand.append((sum(sing)/math.sqrt(d)+rng.uniform(0,.08),r,sg,(n,p)))
        cand.sort(key=lambda t:-t[0])
        for h,(_,r,sg,sub) in enumerate(cand[:10]):
            if time.monotonic()>=stop or win: break
            until = time.monotonic()+(stop-time.monotonic())/(min(len(cand),10)-h)
            pivots(sub,(r,sg),until)
    print(name,dict(stats),"best exact-integer candidate",best,"WIN",win,flush=True)
    return win

a = (0,0)
b = (a,a)
c = (a,0)
for name,inst,tm,folds in [
    ("cyclic333",cyclic((3,3,3)),39,True),
    ("cyclic233",cyclic((2,3,3)),19,True),
    ("cyclic335",cyclic((3,3,5)),27,True),
    ("four-leaf balanced",tree(b),11,False),
    ("four-leaf comb",tree((c,0)),11,False),
    ("five-leaf mixed",tree((a,c)),22,True),
    ("six-leaf mixed",tree((c,c)),26,True),
    ("seven-leaf mixed",tree((b,c)),26,True),
    ("eight-leaf balanced",tree((b,b)),28,True)]:
    if search(name,inst,tm,folds): break
```
