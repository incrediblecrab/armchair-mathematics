```python
from collections import Counter
from functools import lru_cache
from heapq import nlargest
from time import monotonic

N, K, q = 511, 15, 109
limit = 31752 - 252*q
wt = (0,224,189,144,84)
R = int.bit_count

def bits(m):
    while m:
        u = m & -m
        yield u
        m ^= u

def sub(s):
    t = s
    while True:
        yield t
        if not t:
            break
        t = (t-1) & s

def comparable(a,b):
    return (a & b) in (a,b)

def experiment(sizes, layer):
    b,x,y,n = sizes
    U = K | (((1 << (b+x))-1) << 4)
    V = (((1 << b)-1) << 4) | (((1 << y)-1) << (4+b+x))
    # Whole container is an antichain. No symmetry assumption on its subfamilies.
    M = sorted({U,V} | {a for a in range(512) if R(a)==layer and
               a not in (K,N^K) and not comparable(a,U) and not comparable(a,V)})
    opt = [a for a in M if a not in (U,V)]
    om = len(M)-q
    if om < 0:
        return print(sizes,layer,"container too small",len(M))
    index = {a:1 << i for i,a in enumerate(opt)}
    allopt = (1 << len(opt))-1
    probes = []
    Kreq = []
    for s in range(1,512):
        i = R(s)
        if i>4:
            continue
        cells = {t:0 for t in sub(s)}
        for a,v in index.items():
            cells[a&s] |= v
        fixed = {U&s,V&s}
        modes = [(v,wt[i]) for t,v in cells.items() if t not in fixed and R(v)<=om]
        if i==4 and not ({s,N^s} & {U,V}):
            v = index.get(s,0) | index.get(N^s,0)
            if R(v)<=om:
                modes.append((v,42))
        if s==K:
            Kreq = [v for t,v in cells.items() if t not in fixed]
            modes = [(0,42)]
        probes.append((i,modes))
    seen = set()
    count = Counter()
    deadline = monotonic()+29
    root_info = []
    witness = []

    def certify(H):
        keep = {U,V}
        for c in Kreq:
            v = c & ~H
            keep.add(opt[(v & -v).bit_length()-1])
        for a in opt:
            if len(keep)==q:
                break
            if not index[a] & H:
                keep.add(a)
        assert len(keep)==q and len({a&K for a in keep})==16
        h = [0]*5
        t4 = 0
        for s in range(512):
            i = R(s)
            if i<=4 and len({a&s for a in keep}) == 1<<i:
                h[i] += 1
                t4 += i==4 and s not in keep and (N^s) not in keep
        D252 = 252+224*h[1]+189*h[2]+144*h[3]+84*h[4]-252*q
        score = 31752+42*t4-D252
        assert score>31752 and 126-h[4]>=11
        witness.append((sorted(keep),h,t4,D252,score))

    def visit(H):
        if H in seen or witness:
            return
        seen.add(H)
        if len(seen)%64==1 and monotonic()>deadline:
            raise TimeoutError
        k = om-R(H)
        if any(not (c & ~H) for c in Kreq):
            count["K impossible"] += 1
            return
        cheap = Counter()
        base = missing0 = missing1 = missingAll = independent = 0
        groups = []
        singleton = set()
        for i,modes in probes:
            feas = [(f & ~H,w) for f,w in modes if R(f & ~H)<=k]
            z = max((w for f,w in feas if not f),default=0)
            base += z
            missing0 += i==4 and z==84
            missing1 += i==4 and any(w==84 and R(f)<=1 for f,w in feas)
            missingAll += i==4 and any(w==84 for f,w in feas)
            independent += max((w for f,w in feas),default=0)
            local = {}
            exp = []
            for f,w in feas:
                if not f or w<=z:
                    continue
                if f & (f-1):
                    exp.append((f,w-z))
                else:
                    local[f] = max(local.get(f,0),w-z)
            cheap.update(local)
            singleton.update(local)
            # If a cheaper singleton mode pays at least as much on every
            # realization of f, this expensive mode never needs branching.
            exp = [(f,w) for f,w in exp
                   if not any((f & a) and v>=w for a,v in local.items())]
            if exp:
                groups.append((max(w for _,w in exp),{f for f,_ in exp}))
        # Exact separated dual for the singleton modes: a probe's excess
        # is at most the sum of its charges on omitted members. The member
        # oracle omits the k largest charges, since M is an antichain.
        cheapUB = base + sum(nlargest(k,cheap.values()))
        ub = min(independent,cheapUB+sum(w for w,_ in groups))
        if not H:
            root_info.extend([base,cheapUB,ub,missingAll])
        if ub<=limit or missingAll<11:
            count["bound"] += 1
            return
        if base>limit and missing0>=11:
            certify(H)
            return
        if cheapUB<=limit:
            # Leave some expensive modes unbranched, paying their full
            # possible increment in the dual, up to the exact cutoff.
            budget = limit-cheapUB
            need = set()
            for w,fs in sorted(groups,key=lambda g:-len(g[1])/g[0]):
                if w<=budget:
                    budget -= w
                else:
                    need.update(fs)
        elif missing1<11:
            # A feasible assignment must use an expensive missing four-mode.
            need = {f & ~H for i,ms in probes if i==4 for f,w in ms
                    if w==84 and 2<=R(f & ~H)<=k}
        else:
            need = singleton | {f for _,fs in groups for f in fs}
        if not need:
            return
        # Union branch: realizing a footprint implies realizing any of its
        # subsets, so inclusion-minimal footprints cover all these branches.
        bybit = {}
        for f in sorted(need,key=lambda z:(R(z),z)):
            if any(any((p & f)==p for p in bybit.get(a,())) for a in bits(f)):
                continue
            bybit.setdefault(f & -f,[]).append(f)
            visit(H|f)

    try:
        visit(0)
        status = "WITNESS" if witness else "excluded"
    except TimeoutError:
        status = "unfinished"
    print(sizes,"layer",layer,"|M|",len(M),"holes",om,
          "root [base,cheapUB,UB,possible missing 4]",root_info,
          "nodes",len(seen),dict(count),status,flush=True)
    if witness:
        print("masks,h,t4,252D9,score:",witness[0],flush=True)

for sizes in [(0,1,3,1),(1,0,2,2),(0,1,4,0),(1,0,3,1)]:
    for layer in (4,5):
        experiment(sizes,layer)
```
