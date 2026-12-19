```python
from itertools import product, combinations_with_replacement as cwr
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic

begin = monotonic()
class Timeout(Exception): pass
class Found(Exception): pass

def experiment(mode, r, seconds):
    shared = mode == "shared-f"
    fixed = mode == "four/site"
    n = r - int(shared)
    T = 2*r+1
    k = T//3
    assert 3*k == T
    deadline = min(begin+279, monotonic()+seconds)
    def clock():
        if monotonic() > deadline:
            raise Timeout
    M = sum(1 << (3*d) for d in range(T+1))
    mask = 7*M
    shifts = (0,) if shared else (0,1,2)
    letters = ((1,0),(-1,0),(1,1),(-1,-1)) if shared else ((1,0),(-1,0),(-1,1))
    def rows(counts):
        u = [set() for _ in range(3)]
        for a in product(*(range(x+1) for x in counts)):
            s = sum(x*p for x,(p,q) in zip(a,letters))%3
            z = sum(x*q for x,(p,q) in zip(a,letters))%3
            u[s].add((sum(a),z))
        return tuple(tuple(sorted(o)) for o in u)
    if fixed:
        types = [x for x in product(range(5),repeat=3) if sum(x)==4]
    else:
        types = [x for x in product(range(3),repeat=len(letters))
                 if not shared or x<=x[::-1]]
    types.sort(key=lambda x:(sum(x),x))
    m = list(map(sum,types))
    opt = list(map(rows,types))

    @lru_cache(110000)
    def step(p,row,rev):
        a,b,c = p & M,p & (2*M),p & (4*M)
        rot = (p, ((a|b)<<1)|(c>>2), (a<<2)|((b|c)>>1))
        q = 0
        if rev:
            for d,z in row: q |= rot[-z%3] >> (3*d)
        else:
            for d,z in row: q |= rot[z] << (3*d)
        return q & mask

    # Minimal suffix supports for each (number of sites, mass), with the
    # private sum fixed to zero. A larger support cannot destroy a witness.
    def minimal(xs):
        keep = []
        for i,x in enumerate(sorted(xs,key=int.bit_count)):
            if i%500==0: clock()
            if not any((y & x)==y for y in keep):
                keep.append(x)
        return tuple(keep)
    small = defaultdict(set)
    for sz,oo in zip(m,opt): small[sz].add(oo[0])
    for sz,ss in small.items():
        small[sz] = [row for row in ss if not any(
            x!=row and set(x)<=set(row) for x in ss)]
    back = [{0:(1<<(3*T),)}]

    # A missing mark in the relaxed search is not yet a counterexample.
    # Return an actual mark, so full triple placements can be checked.
    @lru_cache(400)
    def markhalf(ids,rev,d,goal):
        if rev:
            P = tuple(1<<(3*(T-1)+(goal if shared else t)) for t in shifts)
        else:
            P = (sum(1<<(9*j) for j in range(d+1)),)*len(shifts)
        A = {P:()}
        for i in ids:
            clock()
            B = {}
            for p,h in A.items():
                for x in range(3):
                    q = tuple(step(y,opt[i][(-t-x)%3],rev)
                              for t,y in zip(shifts,p))
                    if q not in B: B[q]=h+(x,)
            # Keeping all keys is also exact; avoid quadratic pruning on
            # unusually large intermediate lists.
            if len(B)<1000:
                cut = {}
                for p in sorted(B,key=lambda p:sum(map(int.bit_count,p))):
                    if not any(all((u&v)==u for u,v in zip(q,p)) for q in cut):
                        cut[p]=B[p]
                B=cut
            A=B
        return tuple(A.items())

    def missing(ids,d):
        a,b = ids[:n//2],ids[n//2:]
        left = markhalf(a,False,d,0)
        for goal in range(3 if shared else 1):
            right = markhalf(b,True,0,goal)
            for i,(p,h) in enumerate(left):
                if i%64==0: clock()
                for q,g in right:
                    if not any(u&v for u,v in zip(p,q)):
                        return h+g+((-goal%3,) if shared else ())
        return None

    def exact_actual(C,h):
        # Full multiplicities, no whole-triple restriction. A zero Boolean
        # coefficient means exactly zero indexed subsequences.
        O = list(map(rows,C))
        ans = []
        for e,t in product(range(2),range(3)):
            if shared and (t+e*h[-1])%3:
                ans.append(0)
                continue
            p=1
            for i in range(n):
                s=(-(0 if shared else t)-e*h[i])%3
                p=step(p,O[i][s],False)
            ans.append((p>>(3*(T-e)+t))&1)
        return ans

    def placements(ids,d,h):
        C=[list(types[i]) for i in ids]
        def attempt(js):
            for j in js: C[j//len(letters)][j%len(letters)]+=3
            ans=exact_actual(C,h)
            if not any(ans):
                print("CERTIFIED ZERO",mode,"r",r,"counts",C,"mark",h,
                      "six branch indicators",ans,flush=True)
                raise Found
            for j in js: C[j//len(letters)][j%len(letters)]-=3
        if d:
            for j in range(n*len(letters)): attempt([j]*d)
        for i,js in enumerate(cwr(range(n*len(letters)),d)):
            if i%10==0: clock()
            attempt(js)

    hist=Counter()
    relaxed_holes=Counter()
    reported=[]
    visits=0
    def dfs(ids,first,nleft,mass,P,d):
        nonlocal visits
        visits+=1
        if visits%1024==0: clock()
        # P[t] has already had t subtracted in its residue lane.
        Bs=back[nleft].get(mass,())
        if not any((P[0]&b)==0 for b in Bs): return
        if nleft==0:
            if any((p>>(3*T))&1 for p in P): return
            hist[d]+=1
            h=missing(ids,d)
            if h is not None:
                relaxed_holes[d]+=1
                if relaxed_holes[d]==1:
                    print("relaxed hole",mode,r,d,[types[i] for i in ids],h,flush=True)
                placements(ids,d,h)
            return
        for i in range(first,len(types)):
            rem=mass-m[i]
            if rem<(nleft-1)*m[i]: break
            if rem>(nleft-1)*m[-1] or rem not in back[nleft-1]: continue
            Q=tuple(step(p,opt[i][-t%3],False) for t,p in zip(shifts,P))
            dfs(ids+(i,),i,nleft-1,rem,Q,d)

    now=monotonic()
    try:
        for j in range(1,n+1):
            nxt=defaultdict(set)
            for oldmass,ps in back[-1].items():
                for sz,rr in small.items():
                    if oldmass+sz>4*r: continue
                    out=nxt[oldmass+sz]
                    for row in rr:
                        out.update(step(p,row,True) for p in ps)
            back.append({mass:minimal(xs) for mass,xs in nxt.items()})
        print("suffix table ready",mode,r,"last level supports",
              sum(map(len,back[-1].values())),flush=True)
        # With d>=k-1 remove k-1 triples. The remaining marked sequence
        # has length 2r+3=D(C_3^(r+1)). Lift g to (g,1): some zero sum
        # has length 3j with 1<=j<=k, and k-j stored triples finish it.
        for d in (range(1) if fixed else range(k-1)):
            P=tuple(sum(1<<(9*j+(-t)%3) for j in range(d+1)) for t in shifts)
            dfs((),0,n,4*r-3*d,P,d)
            reported.append(d)
        status="COMPLETE"
    except Timeout:
        status="PARTIAL"
    except Found:
        status="COUNTEREXAMPLE"
    print(status,mode,"rank",r,"finished d",reported,"unmarked survivors",
          sorted(hist.items()),"relaxed marked holes",sorted(relaxed_holes.items()),
          "DFS nodes",visits,"table levels",len(back)-1,
          "seconds",round(monotonic()-now,2),flush=True)
    markhalf.cache_clear()
    step.cache_clear()
    return status

for mode,r,budget in [("shared-f",10,50),("four/site",16,33),
                      ("variable",16,100),("shared-f",16,78),
                      ("shared-f",19,35),("four/site",25,25)]:
    if monotonic()-begin>270: break
    if experiment(mode,r,budget)=="COUNTEREXAMPLE": break
```
