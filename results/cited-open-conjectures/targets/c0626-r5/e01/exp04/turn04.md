```python
from itertools import product
from collections import defaultdict, Counter
from multiprocessing import Process
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def run():
    from math import comb
    q = 8
    types = []
    for m in product(range(10), repeat=4):
        n = sum(m)
        if n > 9:
            continue
        r = [1] + [0]*n
        for b, t in enumerate(m):
            for _ in range(t):
                for i in range(n, 0, -1):
                    r[i] |= sum(1 << (j^b) for j in range(4) if r[i-1] >> j & 1)
        if n >= 8 and r[8]&1:
            continue
        types.append((n,tuple(r),m))
    # Independently verify the cutoff: every ten labels admit an eight-zero.
    for m in product(range(11), repeat=4):
        if sum(m)==10:
            total = 0
            for b,n in enumerate(m):
                if n%2: total ^= b
            assert any((i^j)==total and m[i]>0 and m[j]>(i==j)
                       for i in range(4) for j in range(4))

    def domain(v):
        # A global GL(2,2) and independent affine translations at 0,1,2,4
        # can sort row 0 and make 0 a most frequent label at 1,2,4.
        by_n = defaultdict(dict)
        for n,r,m in types:
            if v==0 and tuple(sorted(m, reverse=True))!=m: continue
            if v in (1,2,4) and m[0]!=max(m): continue
            by_n[n][r]=m
        return [(n,r,m) for n,rs in by_n.items() for r,m in rs.items()
                if not any(t!=r and all((a&b)==a for a,b in zip(t,r)) for t in rs)]
    domains = list(map(domain,range(8)))
    print("q8 full spectra, nondominated domain sizes:",list(map(len,domains)),flush=True)
    slv = Solver(name='cadical195')
    pool = IDPool()
    cl = slv.add_clause
    def card(xs,k,equal=False):
        enc = CardEnc.equals if equal else CardEnc.atmost
        for c in enc(xs,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses:
            cl(c)
    picks, caps, leaves, attrs = [],[],[],[]
    for v,ds in enumerate(domains):
        xs = [pool.id() for _ in ds]
        cl(xs); card(xs,1)
        cache={}
        def flag(ids):
            ids=tuple(ids)
            if ids not in cache:
                h=pool.id()
                for j in ids: cl([-xs[j],h])
                cl([-h]+[xs[j] for j in ids])
                cache[ids]=h
            return cache[ids]
        cap=[flag(j for j,(n,r,m) in enumerate(ds) if n>=k) for k in range(1,10)]
        feat={}; leaf={}
        for k,b in product(range(10),range(4)):
            ids=[j for j,(n,r,m) in enumerate(ds) if n>=k and (r[k]>>b)&1]
            if not ids: continue
            h=flag(ids)
            feat[k,b]=h
            leaf[(k,*((k*((v>>i)&1))%q for i in range(3)),b)]=h
        picks.append(xs); caps.append(cap); leaves.append(leaf); attrs.append(feat)
    card([h for row in caps for h in row],47,True)
    for i,j in [(0,v) for v in range(1,8)]+[(1,2),(2,4)]:
        for a,b in zip(caps[i],caps[j]): cl([-b,a])

    def join(L,R):
        D={}
        for (k,a,b,c,s),u in L.items():
            for (l,d,e,f,t),v in R.items():
                if k+l>24: continue
                key=(k+l,(a+d)%8,(b+e)%8,(c+f)%8,s^t)
                if key not in D: D[key]=pool.id()
                cl([-u,-v,D[key]])
        return D
    while len(leaves)>2:
        leaves=[join(leaves[i],leaves[i+1]) for i in range(0,len(leaves),2)]
    for (k,a,b,c,s),u in leaves[0].items():
        v=leaves[1].get((24-k,-a%8,-b%8,-c%8,s))
        if v is not None: cl([-u,-v])

    # Short propagation clauses for common-label witnesses, including
    # every projected profile choosing XOR zero separately in each row.
    buckets=defaultdict(list)
    for g in product(range(10),repeat=4):
        a,b,c,d=g
        buckets[sum(g),(b+d)%8,(c+d)%8,sum(g)%8].append(g)
    nprof=0
    for h in product(range(10),repeat=4):
        a,b,c,d=h
        for g in buckets[24-sum(h),-(b+d)%8,-(c+d)%8,0]:
            x=h+g
            nprof+=1
            for s in (range(4) if any(k%2 for k in x) else (0,)):
                literals=[attrs[v].get((k,s if k%2 else 0)) for v,k in enumerate(x) if k]
                if None not in literals: cl([-z for z in literals])

    print("full q8 CNF, vars,clauses; projected profiles:",slv.nof_vars(),slv.nof_clauses(),nprof,flush=True)
    start=monotonic()
    for budget in (2000,10000,50000,250000,1000000,2000000):
        slv.conf_budget(budget)
        ans=slv.solve_limited()
        print("q8 answer",ans,"conflicts",slv.accum_stats()['conflicts'],
              "seconds",round(monotonic()-start,1),flush=True)
        if ans is False: break
        if ans is True:
            M=set(slv.get_model())
            table=[next(m for h,(n,r,m) in zip(xs,ds) if h in M) for xs,ds in zip(picks,domains)]
            print("CANDIDATE",table,flush=True)
            dp={(0,0,0,0,0):1}
            for v,row in enumerate(table):
                for b,n in enumerate(row):
                    if not n: continue
                    nd=defaultdict(int)
                    for (l,i,j,k,s),w in dp.items():
                        for z in range(min(n,24-l)+1):
                            nd[l+z,(i+(v&1)*z)%8,(j+((v>>1)&1)*z)%8,
                               (k+((v>>2)&1)*z)%8,s^(b if z%2 else 0)]+=w*comb(n,z)
                    dp=nd
            print("indexed N8, N24",dp.get((8,0,0,0,0),0),dp.get((24,0,0,0,0),0),flush=True)
            break
    slv.delete()

if __name__=="__main__":
    p=Process(target=run); p.start(); p.join(273)
    if p.is_alive():
        p.terminate(); p.join()
        print("full q8 solver timed out; no conclusion from this CNF")
    else:
        print("worker exit",p.exitcode)
```
