```python
from itertools import product, permutations
from collections import defaultdict
from functools import lru_cache
from operator import itemgetter
from multiprocessing import Process
from time import monotonic
import numpy as np

def one_label():
    # Pair identical labels in each row. At q=2h and length 6q-1 this
    # leaves capacities <=h-1 totaling >=6h-4, unless a row has a q-zero.
    # Compute a stronger invariant: classify projected avoiders at >=6h-7.
    perms = [itemgetter(*(t ^ sum(((v >> i) & 1) << p[i] for i in range(3))
                          for v in range(8)))
             for p in permutations(range(3)) for t in range(8)]
    canon = lambda m: min(f(m) for f in perms)
    bits = tuple(product(range(2), repeat=8))

    # Directions 2d with sum 6 and coordinate sums 2: d is a recession
    # direction for the normalized target (1,1,1).
    dirs = [tuple(i for i,k in enumerate(d) if k)
            for d in product(range(3),repeat=8)
            if sum(d)==6 and all(sum(d[v] for v in range(8) if v>>j&1)==2
                                 for j in range(3))]
    @lru_cache(None)
    def can_grow(u):
        return any(all(u[i] for i in D) for D in dirs)

    def witness_test(h):
        # With cap h-1 each coordinate total is h or 2h: a target on
        # a face would split 3h into two multiples each less than 2h.
        # Reflections reduce all eight possible targets to (h,h,h).
        X = []
        for g in range((h-1)//2+1):
            for d in range(h-2*g):
                for e in range(h-2*g-d):
                    for f in range(h-2*g-d-e):
                        x=(d+e+f+2*g,h-d-e-g,h-d-f-g,d,h-e-f-g,e,f,g)
                        if all(0<=a<h for a in x):
                            X.append(x)
        X=np.array(X,dtype=np.int16).reshape((-1,8))
        masks=[[int.from_bytes(np.packbits(X[:,v]<=k,bitorder="little").tobytes(),"little")
                for k in range(h)] for v in range(8)]
        full=(1<<len(X))-1
        def test(m,stable=False):
            for t in range(8):
                if stable and not can_grow(tuple(int(m[v^t]>=h//2) for v in range(8))):
                    continue
                z=full
                for v in range(8):
                    if m[v^t]!=h-1:
                        z &= masks[v][m[v^t]]
                        if not z: break
                if z: return True
            return False
        return test

    h=4
    profiles={canon(m) for m in product(range(h),repeat=8) if sum(m)>=6*h-7}
    for _ in range(4):
        test=witness_test(h)
        bad=sorted(m for m in profiles if not test(m))
        print("projected h",h,"tested orbits",len(profiles),"critical avoider orbits",
              len(bad),"maximum avoiding length",max(map(sum,bad),default=6*h-8),flush=True)
        children={canon(tuple(2*a+b for a,b in zip(m,e))) for m in bad for e in bits
                  if 2*sum(m)+sum(e)>=12*h-7}
        if all(sum(2*a>=h for a in m)==6 for m in bad):
            # Extend each shape m to m(H)=m+(H-h)*u, H a multiple of h,
            # u the indicator of its six large rows. A child is 2m(H)+e.
            lifted={canon(tuple(a+h*(2*a>=h) for a in m)) for m in bad}
            test2=witness_test(2*h)
            missing=[m for m in children-lifted if not test2(m,True)]
            print("symbolic doubling base",h,"children",len(children),
                  "in shape list",len(children&lifted),"uncertified",len(missing),flush=True)
            if not missing:
                # A non-shape child has a witness x at 2h and a direction
                # d with the same target, supported on its large rows.
                # x+(2H-2h)d is integral and fits at exponent 2H.
                print("INDUCTION CLOSED; upper bound for projected avoiding length at H>=h:",
                      "6H +",max((sum(m)-6*h for m in bad),default=-8),
                      "; shape list at h:",bad,flush=True)
                break
        profiles=children
        h*=2

def mixed(q,deadline):
    from pysat.solvers import Solver
    from pysat.card import CardEnc,EncType
    from pysat.formula import IDPool
    from math import comb
    import random
    # Every q+2 labels have a q-zero: remove identical pairs down to
    # six labels and use the exact six-label result at q=4.
    cap=q+1
    @lru_cache(None)
    def spectrum(n,support,odd):
        # For a fixed parity mask of the four selected counts, all
        # lengths from the minimum to the maximum in steps of 2 occur.
        R=0
        for p in range(16):
            if p & ~support: continue
            b=0
            for j in range(4):
                if p>>j&1: b^=j
            for k in range(p.bit_count(),n-(p^odd).bit_count()+1,2):
                R |= 1<<(4*k+b)
        return R

    bykind=[[{} for _ in range(cap+1)] for kind in range(3)]
    for n in range(cap+1):
        for a in range(n+1):
            for b in range(n-a+1):
                for c in range(n-a-b+1):
                    m=(a,b,c,n-a-b-c)
                    r=spectrum(n,sum(1<<j for j,t in enumerate(m) if t),
                               sum((t%2)<<j for j,t in enumerate(m)))
                    if (r>>(4*q))&1: continue
                    bykind[0][n][r]=m
                    if a==max(m):
                        bykind[1][n][r]=m
                        if a>=b>=c>=m[3]: bykind[2][n][r]=m
    ds=[]
    for kind in bykind:
        ds.append([(n,r,m) for n,d in enumerate(kind) for r,m in d.items()
                   if not any(s!=r and s&r==s for s in d)])
    domains=[ds[2] if v==0 else ds[1] if v in (1,2,4) else ds[0] for v in range(8)]
    # Catalogue of all feasible projected count vectors with cap q+1.
    buckets=defaultdict(list)
    for a,b,c,d in product(range(cap+1),repeat=4):
        k=a+b+c+d
        if k<=3*q and k%q==0:
            buckets[k,(b+d)%q,(c+d)%q].append((a,b,c,d))
    X=np.array([x+y for (k,i,j),hs in list(buckets.items()) for x in hs
                for y in buckets.get((3*q-k,-i%q,-j%q),())],dtype=np.uint8)
    print("mixed q",q,"domain sizes",list(map(len,domains)),"projected vectors",len(X),flush=True)
    slv=Solver(name="cadical195")
    pool=IDPool()
    cl=slv.add_clause
    def card(xs,k,equal=False):
        fn=CardEnc.equals if equal else CardEnc.atmost
        for c in fn(xs,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses: cl(c)
    picks=[]; caps=[]; feats=[]
    for D in domains:
        xs=[pool.id() for _ in D]
        picks.append(xs); cl(xs); card(xs,1)
        cache={}
        def flag(ids):
            ids=tuple(ids)
            if ids not in cache:
                h=pool.id(); cache[ids]=h
                for j in ids: cl([-xs[j],h])
                cl([-h]+[xs[j] for j in ids])
            return cache[ids]
        caps.append([flag(j for j,(n,r,m) in enumerate(D) if n>=k) for k in range(1,cap+1)])
        feats.append([[flag(j for j,(n,r,m) in enumerate(D) if r>>(4*k+s)&1)
                       for s in range(4)] for k in range(cap+1)])
    card(sum(caps,[]),6*q-1,True)
    for i,j in [(0,v) for v in range(1,8)]+[(1,2),(2,4)]:
        for a,b in zip(caps[i],caps[j]): cl([-b,a])
    rng=np.random.default_rng(20261204)
    rr=random.Random(12345)
    # Seed with clauses for witnesses having zero XOR separately per row.
    idx=rng.choice(len(X),min(45000,len(X)),replace=False)
    for row in X[idx].tolist():
        cl([-feats[v][k][0] for v,k in enumerate(row) if k])
    conv=np.zeros((16,16),dtype=np.uint8)
    for i,j in product(range(16),repeat=2):
        conv[i,j]=sum(1<<s for s in set(a^b for a in range(4) if i>>a&1
                                             for b in range(4) if j>>b&1))
    loops=0; cuts=0
    while monotonic()<deadline:
        slv.conf_budget(30000)
        ans=slv.solve_limited()
        if ans is False:
            print("mixed q",q,"UNSAT; models cut",loops,"learned witness clauses",cuts,
                  "conflicts",slv.accum_stats()["conflicts"],flush=True)
            slv.delete()
            return
        if ans is None: continue
        model=set(slv.get_model())
        chosen=[next(d for h,d in zip(xs,D) if h in model) for xs,D in zip(picks,domains)]
        # Evaluate all 64 projected coordinate targets, then reconstruct
        # short exact witness clauses for a sample of feasible vectors.
        rowbits=np.array([[(r>>(4*k))&15 for k in range(cap+1)] for n,r,m in chosen],dtype=np.uint8)
        poss=[np.ones(len(X),dtype=np.uint8)]
        for v in range(8): poss.append(conv[poss[-1],rowbits[v,X[:,v]]])
        good=np.flatnonzero(poss[-1]&1)
        if not len(good):
            table=[m for n,r,m in chosen]
            print("CANDIDATE q",q,table,flush=True)
            dp={(0,0,0,0,0):1}
            for v,row in enumerate(table):
                for b,n in enumerate(row):
                    if not n: continue
                    nd=defaultdict(int)
                    for (k,i,j,l,s),w in dp.items():
                        for z in range(min(n,3*q-k)+1):
                            nd[k+z,(i+(v&1)*z)%q,(j+((v>>1)&1)*z)%q,
                               (l+((v>>2)&1)*z)%q,s^(b if z%2 else 0)]+=w*comb(n,z)
                    dp=nd
            print("indexed N_q,N_3q",dp.get((q,0,0,0,0),0),dp.get((3*q,0,0,0,0),0),flush=True)
            slv.delete()
            return
        for t in rng.choice(good,min(192,len(good)),replace=False):
            target=0; clause=[]
            for v in range(7,-1,-1):
                k=int(X[t,v])
                if not k: continue
                a=int(rowbits[v,k]); b=int(poss[v][t])
                opts=[s for s in range(4) if a>>s&1 and b>>(target^s)&1]
                s=rr.choice(opts)
                clause.append(-feats[v][k][s])
                target^=s
            assert target==0
            cl(clause); cuts+=1
        loops+=1
    print("mixed q",q,"unresolved; models cut",loops,"witness clauses",cuts,flush=True)
    slv.delete()

if __name__=="__main__":
    start=monotonic()
    p=Process(target=one_label)
    p.start(); p.join(65)
    if p.is_alive(): p.terminate(); p.join(); print("symbolic loop time cap",flush=True)
    for q in (16,32):
        stop=start+277
        if stop-monotonic()<15: break
        p=Process(target=mixed,args=(q,stop-3))
        p.start(); p.join(max(1,stop-monotonic()))
        if p.is_alive(): p.terminate(); p.join(); print("mixed search time cap at",q,flush=True)
        else: print("mixed worker exit",p.exitcode,flush=True)
```
