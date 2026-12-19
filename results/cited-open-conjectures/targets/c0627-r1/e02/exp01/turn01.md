```python
import os, sys, tempfile, subprocess
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="egz_caps_"))
script = work / "search.py"
script.write_text(r'''
import sys, time, itertools, math, random, base64, zlib
from collections import defaultdict, Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

q0, s0, start, seconds = map(int, sys.argv[1:])
deadline = time.monotonic() + seconds
P = ((np.arange(32)[:, None] >> np.arange(5)) & 1).astype(np.int32)
pc = int.bit_count
perms = list(itertools.permutations((1,2,3)))
maps = [[sum(((x >> j) & 1) << i for i,j in enumerate((0,*p,4)))
         for x in range(32)] for p in perms]

def orbits(s):
    # Only permute the three equal-coefficient vertices, independently on
    # either side; transposition is also valid. Weight counts labeled supports.
    outer = defaultdict(list)
    for a,b in itertools.product(range(32), repeat=2):
        outer[pc(a)+pc(b)].append((a,b))
    mids = list(itertools.combinations_with_replacement(range(32),3))
    random.Random(1701).shuffle(mids)
    seen = set()
    for mid in mids:
        for a,b in outer[s-sum(map(pc,mid))]:
            x = (a,*mid,b)
            if x in seen:
                continue
            xt = tuple(sum(((v>>j)&1)<<i for i,v in enumerate(x)) for j in range(5))
            orb = {(f[y[0]], *sorted(f[v] for v in y[1:4]), f[y[4]])
                   for y in (x,xt) for f in maps}
            seen.update(orb)
            weight = sum(1 if y[1]==y[3] else 3 if y[1]==y[2] or y[2]==y[3]
                         else 6 for y in orb)
            yield x,weight

def comps(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in comps(n-i,k-1):
                yield (i,*tail)

def margins(q):
    ans = []
    for t in range(q):
        v = tuple(a*t % q for a in (-1,1,1,1,-2))
        n,rem = divmod(6*q-sum(v),q)
        assert rem == 0
        for z in comps(n,5):
            ans.append(tuple(a+q*b for a,b in zip(v,z)))
    return np.array(ans,dtype=np.int32)

def direct_certificate(M,q):
    # Independent verifier: generate margins from the three actual coordinates,
    # not from the scalar parameter. Out-of-cap margins are trivially impossible.
    L = 6*q
    def direct(bounds):
        out = []
        for a,b,c,d in itertools.product(*(range(int(h)+1) for h in bounds[:4])):
            e = L-a-b-c-d
            if (0 <= e <= bounds[4] and (c+d+e)%q==0
                and (b+d+e)%q==0 and (b+c+e)%q==0):
                out.append((a,b,c,d,e))
        return out
    rr,cc = direct(M.sum(1)),direct(M.sum(0))
    rectrows = P@M
    table = bytearray()
    for r in rr:
        ri = P@r
        for c in cc:
            bad = np.flatnonzero(ri > np.minimum(rectrows,c).sum(axis=1))
            assert len(bad), ("survivor failed independent check",r,c)
            table.append(int(bad[0]))
    print("INDEPENDENT ZERO CERTIFICATE", "q",q,"M",M.tolist(),
          "bounded margins in lex order",len(rr),len(cc),
          "row-mask table (R-major, base85(zlib(bytes)))",
          base64.b85encode(zlib.compress(table,9)).decode(),flush=True)

example_printed = False
def example(M,r,c,q):
    global example_printed
    if example_printed:
        return
    import networkx as nx
    G = nx.DiGraph()
    for i in range(5):
        G.add_edge(10,i,capacity=int(r[1<<i]))
        G.add_edge(i+5,11,capacity=int(c[1<<i]))
        for j in range(5):
            G.add_edge(i,5+j,capacity=int(M[i,j]))
    val,F = nx.maximum_flow(G,10,11)
    X = np.array([[F[i][5+j] for j in range(5)] for i in range(5)])
    A = np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
    assert val==X.sum()==6*q and np.all((0<=X)&(X<=M))
    assert not np.any((X.sum(0)@A)%q) and not np.any((X.sum(1)@A)%q)
    ways = math.prod(math.comb(int(m),int(x)) for m,x in zip(M.flat,X.flat))
    print("CHECKED POSITIVE EXAMPLE",M.tolist(),"selection",X.tolist(),
          "indexed choices for this selection alone",ways,flush=True)
    example_printed = True

class Deadline(Exception): pass

def layer(q,s,skip,stats):
    L,D = 6*q,s*(q-1)-(12*q-6)
    u = min(q-2,D)
    assert u>0
    vals = margins(q)
    subs = vals@P.T
    units = [list(range(1+i*u,1+(i+1)*u)) for i in range(s)]
    base = CardEnc.equals(lits=list(range(1,s*u+1)),bound=D,
                          encoding=EncType.seqcounter)
    chains = [[-b,a] for row in units for a,b in zip(row,row[1:])]
    for idx,(rows,weight) in enumerate(orbits(s)):
        if idx < skip: continue
        if time.monotonic()>=deadline: raise Deadline
        E = P[list(rows)].copy()
        pos = np.flatnonzero(E.ravel())
        count = P@E@P.T
        high = (q-1)*count
        # Exact minimum of each rectangle capacity over this support:
        # remove at most D units in total, leaving at least 1 per occupied cell.
        worst = np.maximum(count,high-D)
        label = np.zeros((5,5),dtype=np.int32)
        label.flat[pos] = 1 << np.arange(s,dtype=np.int32)
        masks = P@label@P.T
        def ordered(b):
            order = np.argsort(np.abs(vals*b.sum()-L*b).sum(1),kind="stable")
            return subs[order]
        rs,cs = ordered(E.sum(1)),ordered(E.sum(0))
        def find(B):
            # For fixed C, intersect all 32 column-cut bounds for every I.
            rr = rs[np.all(rs<=B[:,31],axis=1)]
            if not len(rr): return None
            cc = cs[np.all(cs<=B[31,:],axis=1)]
            for c in cc:
                ub = L + (B-c).min(axis=1)
                ok = np.flatnonzero(np.all(rr<=ub,axis=1))
                if len(ok): return rr[ok[0]],c
            return None

        pair = find(worst)
        if pair is not None:
            stats["one_pair_whole_orbits"] += 1
            if not example_printed:
                M = (q-1)*E
                left = D
                for p in pos:
                    d = min(left,u)
                    M.flat[p] -= d
                    left -= d
                example(M,*pair,q)
        else:
            with Solver(name="g4",bootstrap_with=base.clauses+chains) as sat:
                top = base.nv
                gates = {}
                def gate(mask,h):
                    nonlocal top
                    key = mask,h
                    if key in gates: return gates[key]
                    ids = [i for i in range(s) if (mask>>i)&1]
                    if len(ids)==1: return units[ids[0]][h-1]
                    top += 1
                    z = top
                    lits = [x for i in ids for x in units[i][:h]]
                    enc = CardEnc.atleast(lits=lits,bound=h,top_id=top,
                                          encoding=EncType.seqcounter)
                    top = max(top,enc.nv)
                    for cl in enc.clauses: sat.add_clause([-z,*cl])
                    gates[key] = z
                    return z
                while True:
                    if time.monotonic()>=deadline: raise Deadline
                    if not sat.solve(): break
                    truth = set(x for x in sat.get_model() if x>0)
                    M = (q-1)*E
                    M.flat[pos] -= np.array([sum(x in truth for x in row) for row in units])
                    assert M.sum()==12*q-6 and np.count_nonzero(M)==s
                    actual = P@M@P.T
                    pair = find(actual)
                    stats["sat_cap_models"] += 1
                    if pair is None:
                        print("SURVIVOR",q,s,idx,M.tolist(),flush=True)
                        direct_certificate(M,q)
                        return False
                    # Prefer a pair which still flows after adversarial changes.
                    lo,hi = 0,D
                    while hi-lo>1:
                        h = (lo+hi)//2
                        p = find(np.maximum(worst,actual-h))
                        if p is None: hi=h
                        else: lo,pair=h,p
                    r,c = pair
                    example(M,r,c,q)
                    demand = r[:,None]+c[None,:]-L
                    ii,jj = np.where(demand>worst)
                    bymask = {}
                    for i,j in zip(ii,jj):
                        m = int(masks[i,j])
                        h = int(high[i,j]-demand[i,j]+1)
                        assert 1<=h<=D and m
                        bymask[m] = min(h,bymask.get(m,h))
                    cuts = []
                    for m,h in sorted(bymask.items(),key=lambda z:(z[1],-pc(z[0]))):
                        if not any((m & ~n)==0 for n,_ in cuts):
                            cuts.append((m,h))
                    # Each disjunct requires enough deficit in one cut rectangle.
                    # Every matrix admitting this pair is removed, not just M.
                    assert cuts
                    sat.add_clause([gate(m,h) for m,h in cuts])
                    stats["margin_pair_exclusions"] += 1
            stats["sat_unsat_orbits"] += 1
        stats["finished_orbits"] += 1
        stats["labeled_supports_closed"] += weight
    return True

for q in (8,16):
    if q<q0: continue
    for s in range(s0 if q==q0 else 14,26):
        skip = start if (q,s)==(q0,s0) else 0
        stats = Counter()
        try:
            complete = layer(q,s,skip,stats)
        except Deadline:
            print("PARTIAL",q,s,"first orbit",skip,"next orbit",
                  skip+stats["finished_orbits"],dict(stats),flush=True)
            sys.exit(0)
        if not complete: sys.exit(0)
        if skip==0: assert stats["labeled_supports_closed"]==math.comb(25,s)
        print("EXHAUSTED",q,s,"from orbit",skip,dict(stats),flush=True)
''')
print("Reusable runner:", script, "arguments: q support first_orbit seconds", flush=True)
subprocess.run([sys.executable, os.fspath(script), "8", "14", "0", "245"], check=True)
```
