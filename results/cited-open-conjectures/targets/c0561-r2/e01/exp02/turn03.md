```python
from math import comb
from time import monotonic

def core_orbits(kind):
    if isinstance(kind, tuple):
        c = sum(kind)
        blocks = [((1 << z)-1) << sum(kind[:i]) for i,z in enumerate(kind)]
        key = lambda B: tuple((B&b).bit_count() for b in blocks)
    else:
        c = 6 if kind.startswith("C6") else 7
        if kind == "Fano-full":
            perms = [tuple(((x if i&1 else 0) ^ (y if i&2 else 0) ^
                            (z if i&4 else 0))-1 for i in range(1,8))
                     for x in range(1,8) for y in range(1,8) if y != x
                     for z in range(1,8) if z not in (x,y,x^y)]
        else:
            # The translates of {0,1,3} form the cyclic Fano plane.
            signs = (-1,1) if kind == "C6-dihedral" else (1,)
            perms = [tuple((a+s*i)%c for i in range(c))
                     for a in range(c) for s in signs]
        key = lambda B: min(sum(1<<p[i] for i in range(c) if B>>i&1)
                            for p in perms)
    groups = {}
    for B in range(1<<c):
        groups.setdefault(key(B),[]).append(B)
    return c,list(groups.values())

def exact_vc(c,m,assignment):
    best,wit = -1,None
    for I in range(1<<c):
        H = {}
        for B,r in assignment.items():
            H.setdefault(B&I,set()).add(r)
        if len(H) != 1<<I.bit_count():
            continue
        gap = 0
        for ranks in H.values():
            v = [-1,*sorted(ranks),m+1]
            gap = max(gap,max(b-a-1 for a,b in zip(v,v[1:])))
        k = m-gap
        if I.bit_count()+k>best:
            best,wit = I.bit_count()+k,(I,k)
    return best,wit

def mixed_opt(kind,n,d,limit):
    c,O = core_orbits(kind)
    L,m,K = len(O),n-c,d+1
    reps = [o[0] for o in O]
    pats = [[{b&I for b in o} for o in O] for I in reps]
    dim = [max(I.bit_count() for I,p in zip(reps,pats)
               if len(p[i]) == 1<<I.bit_count()) for i in range(L)]
    opts = [sorted((r for r in range(m+1) if min(r,m-r)+v<=d),
                   key=lambda r:(-comb(m,r),r)) for v in dim]
    vs = [(i,r) for i in range(L) for r in opts[i]]
    idx = {v:t for t,v in enumerate(vs)}
    w = [len(O[i])*comb(m,r) for i,r in vs]
    tot = [reps[i].bit_count()+r for i,r in vs]
    ids = [[idx[i,r] for r in rr] for i,rr in enumerate(opts)]
    covers = [0]*len(vs)
    fill = guards = off = 0
    for I,pp in zip(reps,pats):
        k = K-I.bit_count()
        if not 0<=k<=m:
            continue
        masks = set()
        P = I
        while True:
            allowed = [i for i in range(L) if P in pp[i]]
            for j in range(k+1):
                masks.add(sum(1<<idx[i,r] for i in allowed for r in opts[i]
                              if j<=r<=j+m-k))
            if not P:
                break
            P = (P-1)&I
        if 0 in masks:
            continue
        kept = []
        for mask in sorted(masks,key=int.bit_count):
            if any((u&mask)==u for u in kept):
                continue
            kept.append(mask)
            bits = mask
            while bits:
                bit = bits&-bits
                covers[bit.bit_length()-1] |= 1<<off
                bits ^= bit
            fill |= 1<<off
            off += 1
        guards |= 1<<off
        off += 1
    def ok(missing):
        return ((missing+fill)&guards)==guards

    le = [[any((B&reps[j])==B for B in o) for j in range(L)] for o in O]
    comp = []
    for t,(i,r) in enumerate(vs):
        comp.append([sum(1<<a for a,s in enumerate(opts[j])
                         if i!=j and not (le[i][j] and r<=s or le[j][i] and s<=r)
                         and ok(fill & ~(covers[t]|covers[idx[j,s]])))
                     for j in range(L)])
    full = [(1<<len(rr))-1 for rr in opts]
    bound = comb(n,d)
    best,bestset = 0,[]
    # Start with a changed orbit, then try restoring the whole d-layer or its complement.
    for t,(i,r) in enumerate(vs):
        for h in {d,n-d} - {tot[t]}:
            extra = sorted((idx[j,h-B.bit_count()] for j,B in enumerate(reps)
                            if (j,h-B.bit_count()) in idx),key=w.__getitem__,reverse=True)
            selected,dom,miss,M = [t],comp[t][:],fill&~covers[t],w[t]
            for u in extra:
                j,s = vs[u]
                if not dom[j]>>opts[j].index(s)&1:
                    continue
                new = miss & ~covers[u]
                if ok(new):
                    selected.append(u)
                    dom = [a&b for a,b in zip(dom,comp[u])]
                    miss,M = new,M+w[u]
            if len(selected)>1 and M>best:
                best,bestset = M,selected

    nodes = 0
    trail = []
    start = monotonic()
    class Budget(Exception): pass
    class Hit(Exception): pass
    def dfs(dom,miss,M,ranks):
        nonlocal best,bestset,nodes
        nodes += 1
        if nodes%4096==0 and monotonic()-start>limit:
            raise Budget
        if M>best and ranks & (ranks-1):
            best,bestset = M,trail[:]
            if best>bound:
                raise Hit
        upper,pick,bestkey = M,-1,(-1,-1)
        for i,bits in enumerate(dom):
            if bits:
                a = (bits&-bits).bit_length()-1
                v = w[ids[i][a]]
                upper += v
                key = (v,-bits.bit_count())
                if key>bestkey:
                    bestkey,pick = key,i
        if upper<=best or pick<0:
            return
        bits = dom[pick]
        while bits:
            bit = bits&-bits
            bits ^= bit
            t = ids[pick][bit.bit_length()-1]
            nxt = miss & ~covers[t]
            if ok(nxt):
                trail.append(t)
                dfs([a&b for a,b in zip(dom,comp[t])],nxt,M+w[t],ranks|1<<tot[t])
                trail.pop()
        dom[pick] = 0
        dfs(dom,miss,M,ranks)
    status = "EXACT"
    try:
        # All groups used here commute with complementation, so only half
        # of the possible missing pure-tail trace weights need be considered.
        for j in range(K//2+1) if K<=m else [None]:
            dom = [sum(1<<a for a,r in enumerate(rr)
                       if j is None or not j<=r<=j+m-K) for rr in opts]
            dfs(dom,fill,0,0)
    except Budget:
        status = "LOWER-BOUND"
    except Hit:
        status = "HIT"
    assignment = {B:r for t in bestset for i,r in [vs[t]] for B in O[i]}
    assert all(r>s for B,r in assignment.items() for D,s in assignment.items()
               if B!=D and B&D==B)
    assert sum(comb(m,r) for r in assignment.values())==best
    D,wit = exact_vc(c,m,assignment)
    assert D<=d and len({B.bit_count()+r for B,r in assignment.items()})>=2
    print(kind,(n,d),status,"mixed M",best,"deficit",bound-best,"VC",D,
          "shattered (core mask,tail count)",wit,"nodes",nodes,flush=True)
    if (n,d)==(16,4) and kind in ((4,0,3),"Fano-full","C6-dihedral") or best>bound:
        print("  retained (orbit min mask, tail rank):",
              sorted((reps[vs[t][0]],vs[t][1]) for t in bestset),flush=True)

for n,d in [(16,4),(12,4),(18,5)]:
    for kind in [(4-o,o,3-o) for o in range(4)]+[
            "C6-dihedral","C6-cyclic","Fano-full","Fano-cyclic"]:
        mixed_opt(kind,n,d,7)
```
