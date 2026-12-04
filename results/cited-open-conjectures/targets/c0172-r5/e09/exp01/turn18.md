```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Solver
start=time.monotonic()
def norm(t):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in t)
@lru_cache(None)
def path(k):
    if k==1: return ((0,),)
    return tuple(t+(c,) for t in path(k-1) for c in range(min(3,max(t)+1)+1) if c!=t[-1])
@lru_cache(None)
def cyc(k): return tuple(t for t in path(k) if t[-1]!=t[0])
@lru_cache(None)
def idx(k): return {t:i for i,t in enumerate(cyc(k))}
def bits(x):
    while x:
        b=x&-x; x-=b
        yield b.bit_length()-1
def union(it):
    v=0
    for x in it: v|=x
    return v
def minimal(xs):
    ans=[]
    for x in sorted(set(xs),key=lambda q:(q.bit_count(),q)):
        if not any(a&x==a for a in ans): ans.append(x)
    return tuple(ans)

# Grow actual cap-core signatures, with no bound on interior vertices:
# (i) weld two smaller disks to the two sides of a root triangle;
# (ii) add a triangle across two consecutive edges, retiring their
# common vertex from the boundary. If this creates a parallel edge,
# the resulting interior digon can be excised: it attaches at two
# adjacent vertices and extends any prescribed distinct colors there.
# Only the maximum intermediate boundary size W is bounded.
@lru_cache(None)
def pull(k,j,side):
    l=j+1 if side==0 else k-j
    out=[0]*len(cyc(l))
    for u,t in enumerate(cyc(k)):
        if len({t[0],t[j],t[-1]})<3: continue
        p=norm(t[:j+1] if side==0 else t[j:])
        out[idx(l)[p]]|=1<<u
    return out
@lru_cache(None)
def lift(k,j,side,s): return union(pull(k,j,side)[u] for u in bits(s))
@lru_cache(None)
def cutmap(k):
    out=[]
    for t in cyc(k+1):
        p=t[:-1]
        out.append(1<<idx(k)[p] if p[0]!=p[-1] else 0)
    return out
@lru_cache(None)
def cut(k,s): return union(cutmap(k)[u] for u in bits(s))
@lru_cache(None)
def rotmaps(k):
    J=idx(k)
    return tuple(tuple(1<<J[norm(t[z:]+t[:z])] for t in cyc(k)) for z in range(k))
def rotations(k,s):
    return {union(r[u] for u in bits(s)) for r in rotmaps(k)}
def shell(W,prev):
    D={k:prev.get(k,()) for k in range(2,W+1)}
    D[2]=(1,)
    for it in range(80):
        new={2:(1,)}
        for k in range(3,W+1):
            cand=set(D[k])
            if k<W:
                # A cut at the rooted end produces a new root, so restore
                # all boundary rotations before the next iteration.
                for s in {cut(k,v) for v in D[k+1]}:
                    cand.update(rotations(k,s))
            for j in range(1,k-1):
                L=[lift(k,j,0,v) for v in D[j+1]]
                R=[lift(k,j,1,v) for v in D[k-j]]
                cand.update(x&y for x in L for y in R)
            assert 0 not in cand
            new[k]=minimal(cand)
        if all(set(new[k])==set(D[k]) for k in D):
            return new,it,True
        D=new
        if time.monotonic()-start>155: return D,it+1,False
    return D,80,False

@lru_cache(None)
def parts(k):
    P=[()]
    for _ in range(k): P=[p+(x,) for p in P for x in range(max(p,default=-1)+2)]
    return [p for p in P if not any(p[a]==p[c]!=p[b]==p[d] for a,b,c,d in combinations(range(k),4))]
def signed(k,D):
    ss=set(D[k]); tt=cyc(k)
    for a,b in combinations(range(k),2):
        l=b-a; r=k-l
        if min(l,r)<2: continue
        def extend(s,seg):
            return sum(1<<j for j,t in enumerate(tt) if t[a]==t[b] and s>>idx(len(seg))[norm(tuple(t[u] for u in seg))]&1)
        L=[extend(s,list(range(a,b))) for s in signed(l,D)]
        R=[extend(s,list(range(b,k))+list(range(a))) for s in signed(r,D)]
        ss.update(v&w for v in L for w in R if v&w)
    return minimal(ss)
@lru_cache(None)
def rules(k):
    out=[]
    for j,t in enumerate(cyc(k)):
        for d in (1,2,3):
            g=[c not in (0,d) for c in t]; opts=set()
            for p in parts(k):
                if any(p[a]==p[b] and g[a]!=g[b] for a,b in combinations(range(k),2)): continue
                if any(g[a]==g[a-1] and p[a]!=p[a-1] for a in range(k)): continue
                ss={idx(k)[norm(tuple(c^d if m>>z&1 else c for c,z in zip(t,p)))] for m in range(1<<(max(p)+1))}
                opts.add(sum(1<<i for i in ss))
            out.append((j,minimal(opts)))
    return out
def gap(k,D,chordless):
    req=signed(k,D) if chordless else D[k]
    aux={}; cl=[]; n=len(cyc(k))
    for j,opts in rules(k):
        if (1<<j) in opts: continue
        row=[-1-j]
        for m in opts:
            if m not in aux:
                z=aux[m]=1+n+len(aux)
                cl.extend([[-z,1+i] for i in bits(m)])
            row.append(aux[m])
        cl.append(row)
    cl.extend([[1+j for j in bits(s)] for s in req])
    cl.extend([[-1-j for j in bits(s)] for s in D[k]])
    with Solver(name='g4',bootstrap_with=cl) as sol:
        if not sol.solve(): return "complete"
        used={i for i in range(n) if sol.get_model()[i]>0}
        for j in sorted(used):
            if sol.solve(assumptions=[-1-u for u in range(n) if u not in used or u==j]):
                used={i for i in range(n) if sol.get_model()[i]>0}
        return ("abstract gap",len(used),sum(1<<i for i in used))
D={}
for W in (5,6,7,8):
    D,it,done=shell(W,D)
    print("shell width, iterations, closed, minimal signatures by perimeter, elapsed:",
          W,it,done,[len(D[k]) for k in range(2,W+1)],round(time.monotonic()-start,2),flush=True)
    for k in range(4,min(W,6)+1):
        g=gap(k,D,False); h=gap(k,D,True)
        print("cycle",k,"minimal signatures by number of traces",dict(sorted(Counter(x.bit_count() for x in D[k]).items())),
              "ordinary and chordless signed 4CT/Kempe library-cover tests",g,h,flush=True)
    if not done or time.monotonic()-start>110: break
```
