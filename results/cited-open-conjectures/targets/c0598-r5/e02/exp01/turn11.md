```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType

# Unbounded anchor A. A triple (x in B,y in C,z in D) records the
# SUPPORT of its eight A-row patterns, not their multiplicities. Keep
# both y and z when imposing the obligation for guards (a,x).
# First test the case where every cross-pair outside A misses at most
# two vertices of A; then relax this bound. At no point bound |A|.
start = monotonic()
deadline = start + 245
def checktime():
    if monotonic() > deadline:
        raise TimeoutError

def ec(E):
    return sum(1 << (j*(j-1)//2+i) for i,j in E)

bad = [defaultdict(set) for _ in range(3)]
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    E = {tuple(sorted(t)) for t in zip(p,p[1:])}
    for na in range(3):
        q = 6-na
        if na==2 and (4,5) not in E:
            continue
        bad[na][ec((i,j) for i,j in E if j<q)].add(tuple(sorted(
            sum(1<<i for i in range(q) if (i,j) in E) for j in range(q,6))))

E3 = list(combinations(range(3),2))
P3 = list(permutations(range(3)))
def move(s,f,p):
    def perm(t):
        return sum(((t>>v)&1)<<i for i,v in enumerate(p))
    S = sum(1<<perm(t) for t in range(8) if s>>t&1)
    F = sum(((f>>E3.index(tuple(sorted((p[i],p[j])))))&1)<<h
            for h,(i,j) in enumerate(E3))
    return S,F

states = {(s,f) for s in range(1,256) for f in range(8)
          if all(any(s>>t&1 and t&((1<<i)|(1<<j))==0 for t in range(8))
                 for i,j in E3)}
orbits = {}
for sf in sorted(states):
    orb = {move(*sf,p) for p in P3}
    orbits[sf] = min(orb)
print("initial labeled and unordered triple states:",len(states),len(set(orbits.values())),
      flush=True)

@lru_cache(None)
def expand(I,t):
    return sum(((t>>i)&1)<<v for i,v in enumerate(I))

def geometry(kind,f,h):
    if kind=="outside":
        # x,y are guards; z,u,v in D; u,v miss x,y. Their two
        # incomparable rows in A must also miss x,y.
        sides = (0,1,2,2,2)
        ext = []
    else:
        # x,y,z,u,v,w,t with y,u,v in C and z,w,t in D.
        # u,v,w,t witness guards (a,x). Retained y,z are allowed
        # true-twin copies if they were themselves witness vertices.
        sides = (0,1,2,1,1,2,2)
        ext = [(1,5),(1,6),(2,3),(2,4)]
    E = {ij for j,ij in enumerate(E3) if f>>j&1}
    E |= {(i,j) for i,j in combinations(range(len(sides)),2) if sides[i]==sides[j]}
    if kind=="anchor":
        E |= {(3,5),(4,6)} | {ij for j,ij in enumerate(ext) if h>>j&1}
    return sides,E

def formula(kind,f,h,limit,live):
    sides,E = geometry(kind,f,h)
    n = len(sides)
    rows = list(range(1<<n))
    for na in (0,1):
        for I in combinations(range(n),6-na):
            H = ec((a,b) for a,b in combinations(range(len(I)),2) if (I[a],I[b]) in E)
            pr = bad[na].get(H)
            if not pr:
                continue
            if na==0:
                return None
            mask = sum(1<<i for i in I)
            no = {expand(I,v[0]) for v in pr}
            rows = [r for r in rows if r&mask not in no]
    cnf = []
    top = len(rows)
    cache = {}
    def present(yes,no):
        nonlocal top
        key = yes,no
        if key not in cache:
            top += 1
            q = cache[key] = top
            ids = [i for i,r in enumerate(rows,1) if r&yes==yes and not r&no]
            cnf.append([-q]+ids)
            cnf.extend([q,-i] for i in ids)
        return cache[key]
    for I in combinations(range(n),4):
        H = ec((a,b) for a,b in combinations(range(4),2) if (I[a],I[b]) in E)
        mask = expand(I,15)
        for t,u in bad[2].get(H,()):
            v,w = expand(I,t),expand(I,u)
            assert v!=w
            cnf.append([-present(v,mask^v),-present(w,mask^w)])

    for i,j in combinations(range(n),2):
        if sides[i]==sides[j]:
            continue
        pair = (1<<i)|(1<<j)
        cnf.append([present(0,pair)])
        if limit is not None:
            # One selected row per DISTINCT pattern. This is a safe
            # relaxation even if several actual A vertices have that row.
            ids = [k for k,r in enumerate(rows,1) if r&pair==0]
            if len(ids)>limit:
                enc = CardEnc.atmost(ids,bound=limit,top_id=top,encoding=EncType.seqcounter)
                cnf.extend(enc.clauses)
                top = enc.nv

    root = []
    for x in [i for i,s in enumerate(sides) if s==0]:
        for y in [i for i,s in enumerate(sides) if s==1]:
            for z in [i for i,s in enumerate(sides) if s==2]:
                I = (x,y,z)
                g = sum((tuple(sorted((I[a],I[b]))) in E)<<k for k,(a,b) in enumerate(E3))
                mask = expand(I,7)
                vp = [present(expand(I,t),mask^expand(I,t)) for t in range(8)]
                if I==(0,1,2):
                    root = vp
                else:
                    for s in range(256):
                        if (s,g) not in live:
                            cnf.append([-v if s>>i&1 else v for i,v in enumerate(vp)])
    aa = None
    if kind=="outside":
        cnf.extend([[present(8,3|16)],[present(16,3|8)]])
    else:
        aa = [present(t,(7^t)|120) for t in range(8)]
    return Glucose4(bootstrap_with=cnf),root,aa

def prune(kind,limit,live):
    result = set()
    for f in range(8):
        checktime()
        needs = {s:(s if kind=="anchor" else 1) for s,g in live if g==f}
        if not needs:
            continue
        # Simultaneously swapping both orientations of a witness
        # interchanges bits 0<->1 and 2<->3 of its free-edge pattern.
        hs = [0] if kind=="outside" else [
            h for h in range(16) if h<=((h&5)<<1 | (h&10)>>1)]
        for h in hs:
            if not any(needs.values()):
                break
            ctx = formula(kind,f,h,limit,live)
            if ctx is None:
                continue
            sol,root,aa = ctx
            with sol:
                for s in needs:
                    if not needs[s]:
                        continue
                    checktime()
                    ass = [v if s>>i&1 else -v for i,v in enumerate(root)]
                    if kind=="outside":
                        if sol.solve(assumptions=ass):
                            needs[s] = 0
                    else:
                        for a in range(8):
                            if needs[s]>>a&1 and sol.solve(assumptions=ass+[aa[a]]):
                                model = set(sol.get_model())
                                needs[s] &= ~sum(1<<t for t,q in enumerate(aa) if q in model)
        result.update((s,f) for s,v in needs.items() if not v)
    # Every ordering of a realized triple must survive.
    removed = {orbits[sf] for sf in live-result}
    return {sf for sf in result if orbits[sf] not in removed}

try:
    for limit in (2,3,None):
        live = states.copy()
        for step in range(1,21):
            mid = prune("outside",limit,live)
            nxt = prune("anchor",limit,mid)
            print("common-miss cap",limit,"round",step,"outside / full triple counts",
                  len(mid),len(nxt),"elapsed",round(monotonic()-start,1),flush=True)
            if nxt==live or not nxt:
                print("terminal",limit,"flag and row-support-size histogram",
                      sorted(Counter((f.bit_count(),s.bit_count()) for s,f in nxt).items()),
                      "unordered states",len({orbits[sf] for sf in nxt}),flush=True)
                break
            live = nxt
except TimeoutError:
    print("time limit: only fully printed rounds are complete")
```
