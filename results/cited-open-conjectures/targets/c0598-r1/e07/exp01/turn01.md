```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import time, hashlib
from pysat.solvers import Solver

# 0=s, 1=b, 2=c, 3=z, 4=r, 5=d, 6=u, 7=v.
# The cops can use 1,...,n-1; the robber cannot use 0,1,5.
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

pairs5 = list(combinations(range(5), 2))
forbid = {}
path6 = set()
pairs6 = list(combinations(range(6), 2))
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    e = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
    path6.add(sum(1<<j for j,ab in enumerate(pairs6) if ab in e))
    if (0,5) not in e:
        g = sum(1<<j for j,ab in enumerate(pairs5) if ab in e)
        f = sum(1<<j for j in range(4) if (j+1,5) in e)
        forbid.setdefault(g,set()).add(f)

def signature(A, vs, pairs):
    return sum(1<<h for h,(i,j) in enumerate(pairs) if A[vs[i]] >> vs[j] & 1)

def badseed(A):
    for w in combinations(range(1,len(A)),5):
        if signature(A,(0,)+w,pairs6) in path6:
            return (0,)+w

def clauses(A, incremental=False):
    n=len(A)
    ws=(q+(n-1,) for q in combinations(range(1,n-1),3)) if incremental else combinations(range(1,n),4)
    for w in ws:
        for f in sorted(forbid.get(signature(A,(0,)+w,pairs5),())):
            yield tuple(-v if f>>j&1 else v for j,v in enumerate(w))

def run(mask, seconds):
    end=time.monotonic()+seconds
    A=[0]*8
    for i,j in [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(6,1),(6,4),(7,2),(7,4)]+[
            e for h,e in enumerate([(5,6),(5,7),(6,7)]) if mask>>h&1]:
        A[i]|=1<<j
        A[j]|=1<<i
    if (bad:=badseed(A)) is not None:
        print(mask,"marked P6 on",bad,flush=True)
        return
    stats=Counter()
    digest=hashlib.sha256()
    def tick():
        if time.monotonic()>end:
            raise TimeoutError
    def visit(A, K, req):
        tick()
        n=len(A)
        stats["visited"]+=1
        stats["max_order"]=max(stats["max_order"],n)
        Q=((1<<n)-1)&~35  # bits 0,1,5
        cl=[(a|1<<i)&~1 for i,a in enumerate(A)]
        C=list(combinations_with_replacement(range(1,n),2))
        ix={c:i for i,c in enumerate(C)}
        moves=[sorted({ix[tuple(sorted((x,y)))] for x in bits(cl[a]) for y in bits(cl[b])}) for a,b in C]
        safe=[Q&~(cl[a]|cl[b]) for a,b in C]
        reqrows=[0]*len(C)
        for a,b,r in req:
            reqrows[ix[a,b]] |= 1<<r
            assert safe[ix[a,b]]>>r&1

        def grow(x):
            y=0
            for i in bits(x):
                y|=cl[i]
            return y&Q

        def fp(leak):
            rows=safe[:]
            while True:
                support=[grow(x)|l for x,l in zip(rows,leak)]
                new=rows[:]
                for i,ds in enumerate(moves):
                    t=new[i]
                    for d in ds:
                        t &= support[d]
                        if not t: break
                    new[i]=t
                if new==rows: return rows
                rows=new

        def cert(item):
            digest.update((repr(item)+"\n").encode())
        def satisfied(rows):
            return all(not (q&~x) for q,x in zip(reqrows,rows))

        exact=fp([0]*len(C))
        if satisfied(exact):
            print("FINITE HOST",mask,"adjacency masks",A,"required",sorted(req),
                  "surviving states",sum(x.bit_count() for x in exact),flush=True)
            raise StopIteration

        with Solver(name='g3', bootstrap_with=K) as sl:
            leak=[]
            for a,b in C:
                tick()
                leak.append(sum(1<<r for r in bits(Q) if r not in (a,b)
                                and sl.solve(assumptions=[r,-a,-b])))
            upper=fp(leak)
            if not satisfied(upper):
                stats['leaves']+=1
                cert(('loss',n,min((s for s in req if not upper[ix[s[:2]]]>>s[2]&1))))
                return

            options=[]
            for a,b,r in sorted(req):
                if exact[ix[a,b]] >> r & 1: continue
                for d in moves[ix[a,b]]:
                    if cl[r] & (exact[d]|reqrows[d]): continue
                    old=cl[r]&upper[d]
                    options.append((old.bit_count(),r,C[d],(a,b),old,d))
            assert options

            def fresh(r, cd):
                a,b=cd
                if r in cd: return
                fixed={r:True,a:False,b:False}
                assumptions=[v if value else -v for v,value in fixed.items()]
                free=[v for v in range(n-1,0,-1) if v not in fixed]
                def generate(j,m):
                    tick()
                    if not sl.solve(assumptions=assumptions): return
                    if j==len(free):
                        yield m
                        return
                    v=free[j]
                    assumptions.append(-v)
                    yield from generate(j+1,m)
                    assumptions[-1]=v
                    yield from generate(j+1,m|1<<v)
                    assumptions.pop()
                yield from generate(0,1<<r)

            # Count only up to the incumbent for move ordering. Every reply to
            # the selected move is subsequently enumerated, without a cap.
            best=None
            for oc,r,cd,src,old,d in sorted(options):
                if best is not None and oc>=best[0]: continue
                score=oc
                cap=min(best[0] if best else 17,17)
                for _ in fresh(r,cd):
                    score+=1
                    if score>=cap: break
                key=(score,oc,r,cd,src,old)
                if best is None or key<best: best=key
            _,_,r,cd,src,old=best
            cert(('split',n,src,r,cd,old))
            stats['splits']+=1
            for x in bits(old):
                cert(('old',x))
                visit(A,K,req|{cd+(x,)})
            for m in fresh(r,cd):
                cert(('fresh',m))
                B=[a|((m>>j&1)<<n) for j,a in enumerate(A)]+[m]
                visit(B,K+list(clauses(B,True)),req|{cd+(n,)})
    status="CLOSED"
    try:
        visit(A,list(clauses(A)),{(1,2,4),(2,3,6),(1,3,7)})
    except TimeoutError:
        status="PARTIAL (time)"
    except StopIteration:
        status="SURVIVOR"
    print(mask,status,dict(stats),"preorder SHA256",digest.hexdigest(),flush=True)

for mask in range(8):
    run(mask,28)
```
