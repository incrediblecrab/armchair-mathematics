```python
from functools import cache
from itertools import accumulate
from math import comb, factorial, floor, log2
from random import Random
from time import monotonic
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np

# Use two restrictions specific to the proposed grid to reach higher ranks.
# A primal line has at most 5*8 elements; a primal point has at most 8.
# If a flag prefix has accumulated its second (third) excess element,
# its complement has primal rank at most two (one). These bounds apply
# to the ENTIRE remaining suffix, not just its last block.
start = monotonic()

def run(r):
    L, k = r-1, (r-1)//2
    W = factorial(min(120,L+3)).bit_length()+122
    mask = (1<<W)-1
    offsets = tuple(i*W for i in range(k+1))
    stats = [0,0,0]
    rng = Random(r)

    def deadline():
        if monotonic()-start > 268:
            raise TimeoutError

    @cache
    def ins(v,d):
        return tuple(comb(q+d-1,d-1) for q in range(v+1))

    def step(A,B,d):
        total = sum(A)
        aa = list(accumulate(x+y for x,y in zip(A,B)))
        bb = [(total-x)<<W for x in accumulate(A)]
        if d!=1:
            H = ins(len(A)-1,d)
            aa = [x*h for x,h in zip(aa,H)]
            bb = [x*h for x,h in zip(bb,H)]
        return [0]*d+aa,[0]*d+bb

    @cache
    def choose_t(v,t):
        return tuple(comb(q+t-1,q) for q in range(v+1))

    def actual(C,t):
        y = sum(x*h for x,h in zip(C,choose_t(len(C)-1,t)))
        g = tuple((y>>p)&mask for p in offsets)
        assert y>>(W*(k+1))==0 and min(g)>0
        return g

    def limit(cap,d,e):
        cap -= d
        if e>=2: cap=min(cap,40)
        if e>=3: cap=min(cap,8)
        return cap

    def ev(g,a,p):
        # Denominator of the argument magnitude is 2**p.
        y=g[-1]
        for j,c in enumerate(reversed(g[:-1]),1):
            y=(c<<(p*j))-a*y
        return y

    def mesh(Q):
        yield 0,0
        for e in range(-r-5,16):
            q=Q if e>=-18 else max(2,Q//8)
            p=q.bit_length()-1+max(0,-e)
            for m in range(q,2*q):
                yield m<<max(0,e),p

    def root_boxes(g):
        for Q in (16,32,64,128):
            boxes=[]
            sign=1
            prev=(0,0)
            for a,p in mesh(Q):
                h=ev(g,a,p)
                if h==0: continue
                if sign*h<0:
                    lo,q=prev
                    hi=a
                    q1=max(p,q)
                    lo <<= q1-q
                    hi <<= q1-p
                    for _ in range(10):
                        md=lo+hi
                        q1+=1
                        if sign*ev(g,md,q1)>0: lo,hi=md,hi*2
                        else: lo,hi=lo*2,md
                    boxes.append((lo/2**q1,hi/2**q1))
                    sign=-sign
                    if len(boxes)==k: return boxes
                prev=a,p
        return None

    # Numerics are used only to propose dyadic separators. Every conclusion
    # below uses exact signed evaluations or a rigorous rounding bound.
    samples=[(),(0,),(L-1,),(0,L-1),(L-1,L-1),(0,L-2,L-1),
             (L-1,)*3,(0,max(0,L-37),max(0,L-6)),
             (L//2,max(L//2,L-30),L-4)]
    for _ in range(12):
        samples.append(tuple(sorted((rng.randrange(L),
                                     rng.randrange(max(0,L-38),L),
                                     rng.randrange(max(0,L-6),L)))))
    highs,lows=[0.0]*k,[float("inf")]*k
    for pos in dict.fromkeys(samples):
        deadline()
        A,B=[1],[0]
        e,cap=0,120
        for i in range(L):
            d=1+pos.count(i)
            e+=d-1
            cap=limit(cap,d,e)
            if cap<L-i-1+2: break
            A,B=step(A,B,d)
        else:
            C=list(accumulate(x+y for x,y in zip(A,B)))
            for t in sorted({2,cap}):
                g=actual(C,t)
                boxes=root_boxes(g)
                if boxes is None:
                    print("root proposal inconclusive",r,pos,t,flush=True)
                    return False
                for j,(a,b) in enumerate(boxes):
                    highs[j]=max(highs[j],b)
                    lows[j]=min(lows[j],a)
    tests=[]
    groups=[]
    for j,(a,b) in enumerate(zip(highs,lows[1:]),1):
        if a>=b:
            print("sample flag root ranges overlap, not a matroid hit",r,j,a,b,flush=True)
            return False
        group=[]
        for f in (0.5,0.3,0.7,0.15,0.85):
            x=2**((1-f)*log2(a)+f*log2(b))
            p=max(0,13-floor(log2(x)))
            h=round(x*2**p)
            while p and h%2==0: h//=2; p-=1
            if not a<h/2**p<b: continue
            group.append(len(tests))
            tests.append((j,h,p,tuple((-1)**(j+i)*h**i<<(p*(k-i))
                                       for i in range(k+1))))
        if not group: return False
        groups.append(group)
    alive=set(range(len(tests)))
    batch=[]

    def top(x,p):
        return x>>p if p>=0 else x<<(-p)

    def flush():
        if not batch: return True
        deadline()
        # Row and column scalings are positive powers of two. Both factors
        # of every matrix product are floored to <2^52. A dot of m such
        # products has total absolute error < 4*m^2*2^52: input flooring
        # costs <2^53 per term; binary64 multiply/add costs at most
        # 2^-52 relative per operation (FMA is also covered).
        bits=52
        m=k+1
        scales=[g[k//2].bit_length() for g in batch]
        col=[max(x.bit_length()-s for x,s in zip(xs,scales)) for xs in zip(*batch)]
        M=np.array([[top(x,s+p-bits) for x,p in zip(g,col)]
                    for g,s in zip(batch,scales)],dtype=np.float64)
        cold=min(col)
        ids=sorted(alive)
        T=[]
        for ix in ids:
            w=[a<<(b-cold) for a,b in zip(tests[ix][3],col)]
            shift=max(abs(a).bit_length() for a in w)-bits
            T.append([top(abs(a),shift)*(1 if a>=0 else -1) for a in w])
        T=np.asarray(T,dtype=np.float64).T.copy()
        assert M.max()<2**bits and np.abs(T).max()<2**bits
        H=M@T
        err=4*m*m*2**bits
        minima=H.min(axis=0)
        for z in np.flatnonzero(minima<=err):
            ix=ids[z]
            if minima[z]<-err:
                alive.remove(ix)
                continue
            j,a,p,_=tests[ix]
            for i in np.flatnonzero(H[:,z]<=err):
                stats[2]+=1
                if (-1)**j*ev(batch[i],a,p)<=0:
                    alive.remove(ix)
                    break
        stats[1]+=len(batch)
        batch.clear()
        return all(alive.intersection(group) for group in groups)

    def visit(A,B,i,e,cap):
        if i==L:
            stats[0]+=1
            C=list(accumulate(x+y for x,y in zip(A,B)))
            for t in range(2,cap+1):
                batch.append(actual(C,t))
            return len(batch)<384 or flush()
        for d in range(1,5-e):
            ne=e+d-1
            nc=limit(cap,d,ne)
            if nc<L-i-1+2: continue
            a,b=step(A,B,d)
            if not visit(a,b,i+1,ne,nc): return False
        return True

    if not visit([1],[0],0,0,120) or not flush():
        print("separator grid inconclusive; NOT a counterexample",r,stats,
              "gaps",[j for j,g in enumerate(groups,1) if not alive.intersection(g)],
              flush=True)
        return False

    # Independently count admissible profiles and final sizes without
    # evaluating any polynomial, to check that pruning skipped no case.
    @cache
    def total(i,e,cap):
        if i==L: return (1,max(0,cap-1))
        a=b=0
        for d in range(1,5-e):
            ne=e+d-1
            nc=limit(cap,d,ne)
            if nc>=L-i-1+2:
                u,v=total(i+1,ne,nc)
                a+=u; b+=v
        return a,b
    assert total(0,0,120)==tuple(stats[:2])
    seps=[tests[next(ix for ix in g if ix in alive)][1:3] for g in groups]
    print("ALL permitted geometries, class sizes and packings: rank",r,
          "prefix profiles, final-size profiles, exact Horner fallbacks",stats,
          "separator (numerator, denominator exponent)",seps,
          "elapsed",round(monotonic()-start,1),flush=True)
    return True

try:
    for r in (48,116,80,96,64,112,104,72,88,56):
        run(r)
except TimeoutError:
    print("budget reached; only complete rank certificates count",flush=True)
```
