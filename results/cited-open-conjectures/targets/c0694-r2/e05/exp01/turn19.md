```python
from itertools import permutations, product, combinations
from math import comb
from random import Random
from hashlib import sha256

# Lift the previously verified small integer counts to actual, simultaneously
# compatible centers. Also require exact coverage of EVERY member (not just
# the aggregate size) of every odd centralizer orbit of size at most 120.
I = tuple(range(16))
def pack(g):
    return sum(x << (4*i) for i,x in enumerate(g))
ID = pack(I)
swaps = [(4*i,4*j) for i,j in combinations(I,2)]
def sw(g,a,b):
    d = ((g>>a)^(g>>b))&15
    return g^(d<<a)^(d<<b)
def neighbors(g):
    return [sw(g,a,b) for a,b in swaps]
def parity(g):
    return sum(x>y for i,x in enumerate(g) for y in g[i+1:])%2

def run(lens):
    k=sum(lens); m=16-k
    K=[]
    for shifts in product(*(range(v) for v in lens)):
        r=[]
        for l,a in zip(lens,shifts):
            n=len(r); r.extend(n+(i+a)%l for i in range(l))
        K.append(tuple(r))
    c=[]
    for l in lens:
        n=len(c); c.extend(n+(i+1)%l for i in range(l))
    C=pack(tuple(c)+I[k:])
    small={}; odd=[]
    for r in range(3):
        n=k+r
        H=[u+tuple(k+i for i in v) for u in K for v in permutations(range(r))]
        H=[(u,tuple(u.index(i) for i in range(n))) for u in H]
        seen=set()
        for g in permutations(range(n)):
            if g in seen or any(g[i]==i for i in range(k,n)): continue
            orb={tuple(u[g[i]] for i in v) for u,v in H}
            seen.update(orb)
            z=len(orb)*comb(m,r)
            oddity=parity(g)
            if z>(120 if oddity else 60): continue
            members=[]
            for out in combinations(range(k,16),r):
                labels=tuple(range(k))+out
                for t in orb:
                    p=list(I)
                    for i,j in enumerate(t): p[labels[i]]=labels[j]
                    members.append(pack(p))
            members.sort()
            assert len(set(members))==len(members)==z
            if oddity: odd.append(members)
            else: small[members[0]]=members
    # Compare against the independent full cycle-gap orbit enumeration,
    # ruling out any missed small orbit moving more than two outside labels.
    assert (len(small),len(odd))==((76,77) if k==5 else (88,350))
    owner={g:key for key,V in small.items() for g in V}
    extra=[]
    if k==5:
        for s,t in [((0,3,4,2,1),3),((0,4,1,2,3),1),
                    ((1,0,4,2,3),2),((1,3,4,0,2),4)]:
            for i in (0,t):
                g=list(s+I[k:]); g[i],g[k]=g[k],g[i]
                extra.append(owner[pack(g)])
    else:
        for s in [(2,3,0,1,5,4),(3,0,1,2,4,5)]:
            g=list(s+I[k:]); g[k],g[k+1]=g[k+1],g[k]
            extra.append(owner[pack(g)])
    positives={owner[ID],owner[C],*extra}
    assert len(positives)==len(extra)+2
    targets={d for V in odd for d in V}
    print(lens,"small positive orbit sizes",[len(small[q]) for q in sorted(positives)],
          "odd targets to cover individually",len(targets),flush=True)

    for seed in range(4):
        rng=Random(190016+100*k+seed)
        centers=[ID,C]
        covered=set(neighbors(ID)+neighbors(C))
        assert len(covered)==240
        for key in extra:
            candidates=small[key].copy(); rng.shuffle(candidates)
            for e in candidates:
                h=neighbors(e)
                if covered.isdisjoint(h):
                    covered.update(h); centers.append(e); break
            else: break
        if len(centers)!=len(positives): continue
        order=[]
        for z in sorted({len(V) for V in odd}):
            batch=sorted(d for V in odd if len(V)==z for d in V)
            rng.shuffle(batch); order.extend(batch)
        missed=0
        for d in order:
            if d in covered: continue
            # Try unused outside swaps first; fall back to all other swaps.
            fresh=[]; rest=[]
            for a,b in swaps:
                if a>=4*k and ((d>>a)&15)==a//4 and ((d>>b)&15)==b//4:
                    fresh.append((a,b))
                else: rest.append((a,b))
            rng.shuffle(fresh); rng.shuffle(rest)
            for a,b in fresh+rest:
                e=sw(d,a,b)
                if e in owner: continue
                h=neighbors(e)
                if covered.isdisjoint(h):
                    covered.update(h); centers.append(e); break
            else: missed+=1
        assert len(covered)==120*len(centers)
        assert missed==len(targets-covered)
        counts={key:0 for key in small}
        for e in centers:
            if e in owner: counts[owner[e]]+=1
        assert all(v==int(q in positives) for q,v in counts.items())
        complete=sum(all(d in covered for d in V) for V in odd)
        digest=sha256(b"".join(v.to_bytes(8,"little") for v in sorted(centers))).hexdigest()
        print(lens,"seed",seed,"actual compatible centers",len(centers),
              "distinct transposition products",len(covered),
              "exact covered target orbits",complete,"of",len(odd),
              "uncovered individual targets",missed,"sha256",digest,flush=True)
        if not missed: break

for lens in [(5,),(4,2)]: run(lens)
```
