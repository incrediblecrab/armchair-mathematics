```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np

start = time.monotonic()

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def setup(sizes):
    global B, g, E, ei, inc, cap, bm, F, seedadj
    B = tuple(tuple(range(sum(sizes[:h]), sum(sizes[:h+1]))) for h in range(4))
    g = [h for h in range(4) for _ in B[h]]
    E = [(a,b) for b in range(24) for a in range(b) if g[a]^g[b] != 1]
    ei = {e:i for i,e in enumerate(E)}
    inc = [sum(1<<i for i,e in enumerate(E) if a in e) for a in range(24)]
    cap = [9-len(B[g[a]^1]) for a in range(24)]
    bm = tuple(sum(1<<a for a in C) for C in B)
    seedadj = [sum(1<<(a^b^v) for a,b in E if v in (a,b)) for v in range(24)]
    pc = np.fromiter((i.bit_count() for i in range(4096)),np.uint8)
    F = np.flatnonzero((pc[:,None]+pc[None,:]==12).ravel()).astype(np.int32)
    F = F[(F!=4095)&(F!=(4095<<12))]
    assert len(F)==2704154
    profiles.cache_clear()
    subsetopts.cache_clear()
    star.cache_clear()

@lru_cache(None)
def profiles(i,j):
    ans = []
    for t in range(6):
        for N in product(*(range(len(C)+1) for C in B)):
            if sum(N)!=12-t or N[i]<1+(i==j) or not N[j]:
                continue
            rows = [[],[],[]]
            for a in product(*(range(n+1) for n in N)):
                s = sum(a)
                if s%2==0 or s>11-2*t:
                    continue
                q = [12-t-s-N[h^1]+a[h^1]-cap[B[h][0]] for h in range(4)]
                over = [h for h in range(4) if a[h] and q[h]>0]
                if not over:
                    rows[2].append(a)
                special = over[0] if len(over)==1 and a[over[0]]==q[over[0]]==1 else -1
                if a[i] and (not over or special==i): rows[0].append(a)
                if a[j] and (not over or special==j): rows[1].append(a)
            def finish(out,rem,n,lo):
                if not n:
                    if not any(rem): ans.append(tuple(out))
                    return
                for l in range(lo,len(rows[2])):
                    a = rows[2][l]
                    b = tuple(x-y for x,y in zip(rem,a))
                    if min(b)>=0: finish(out+[a],b,n-1,l)
            for a in rows[0]:
                for b in rows[1]:
                    rem = tuple(x-y-z for x,y,z in zip(N,a,b))
                    if min(rem)>=0: finish([a,b],rem,t,0)
    return ans

@lru_cache(120000)
def subsetopts(m,n):
    if n==0: return (0,)
    if n<0 or m.bit_count()<n: return ()
    return tuple(sum(1<<v for v in c) for c in combinations(bits(m),n))

@lru_cache(120000)
def star(u,m):
    return sum(1<<ei[tuple(sorted((u,v)))] for v in bits(m&seedadj[u]))

def mand(R,K):
    for v in range(24):
        d = (R&inc[v]).bit_count()
        assert d<=cap[v]
        if d==cap[v]: K |= inc[v]&~R
    assert not R&K
    return K

def edgeid(a,b): return ei[tuple(sorted((a,b)))]

def root_instance(x,y,rows):
    free = [list(v for v in C if v not in (x,y)) for C in B]
    seen = R = 0
    for s,row in enumerate(rows):
        C = [x] if s==0 else [y] if s==1 else []
        for h,a in enumerate(row):
            n = a-int(s==0 and g[x]==h)-int(s==1 and g[y]==h)
            C += free[h][:n]
            del free[h][:n]
        for v in C: R |= star(v,seen)
        seen |= sum(1<<v for v in C)
    return R & ~(1<<edgeid(x,y))

def audit(R):
    p = np.zeros(1<<24,dtype=np.uint16)
    p[0] = 1
    for h,(u,v) in enumerate(E):
        if R>>h&1: continue
        w,z = 1<<u,1<<v
        p[z:2*z].reshape(-1,2,w)[:,1,:] += p[:z].reshape(-1,2,w)[:,0,:]
    q = p[F]
    assert p[4095]==p[4095<<12]==0
    bad = np.flatnonzero(q==0)
    if len(bad):
        s = int(F[bad[0]])
        return len(bad),(list(bits(s)),int(p[((1<<24)-1)^s]))
    return 0,int(q.min())

def options(e,R,K,limit):
    x,y = E[e]
    special = 1<<e
    H = mand(R,K|special)&~special
    forb = [sum(1<<(E[h][0]^E[h][1]^v) for h in bits(inc[v]&H)) for v in range(24)]
    out = set()
    for rows in profiles(g[x],g[y]):
        def rec(l,seen,blocked,prev,M):
            if l==len(rows):
                out.add(M)
                return
            a = rows[l]
            z = x if l==0 else y if l==1 else None
            if z is not None and (blocked>>z)&1: return
            cand = ~(seen|blocked|(1<<x)|(1<<y))
            pools = [subsetopts(cand&bm[h],a[h]-int(z is not None and g[z]==h)) for h in range(4)]
            for cc in product(*pools):
                C = sum(cc) | (1<<z if z is not None else 0)
                if l>=3 and a==rows[l-1] and C<=prev: continue
                add = ban = 0
                for v in bits(C):
                    add |= star(v,seen)
                    ban |= forb[v]
                add &= ~special
                M2 = M | add
                if any((M2&inc[v]).bit_count()>cap[v] for v in bits(C|seen)): continue
                rec(l+1,seen|C,blocked|ban,C,M2)
                if len(out)>=limit: return
        rec(0,0,0,0,R)
        if len(out)>=limit: break
    return out

def reps(R,K):
    H = mand(R,K)
    # A transposition within a block preserves R and K if the other 22
    # entries in the vertices' colored adjacency rows agree.
    color = [[0]*24 for _ in range(24)]
    for h,(u,v) in enumerate(E):
        color[u][v] = color[v][u] = 2 if R>>h&1 else 1 if K>>h&1 else 0
    cl = []
    for v in range(24):
        cl.append(next((cl[w] for w in range(v) if g[w]==g[v] and
                        all(color[v][z]==color[w][z] for z in range(24) if z not in (v,w))),v))
    seen = set()
    def priority(e):
        x,y = E[e]
        return (int(x//12==y//12),cap[x]+cap[y],-((R&inc[x]).bit_count()+(R&inc[y]).bit_count()),e)
    for h in sorted(bits(H),key=priority):
        u,v = E[h]
        k = tuple(sorted((cl[u],cl[v])))
        if k not in seen:
            seen.add(k)
            yield h

def probe(R,K,upper):
    best = None
    for e in reps(R,K):
        lim = (len(best[1]) if best else upper+1)
        opts = options(e,R,K,lim)
        if not opts: return e,[]
        if len(opts)<lim and R not in opts:
            best = e,sorted(opts)
    return best

def edge_list(m): return [E[i] for i in bits(m)]

for sizes in [(3,9,3,9),(3,9,5,7),(5,7,5,7)]:
    setup(sizes)
    x,y = B[0][0],B[2][0]
    K = 1<<edgeid(x,y)
    roots = profiles(0,2)
    print("seed",sizes,"root", (x,y),"profiles",len(roots),flush=True)
    stats = Counter()
    for j,rows in enumerate(roots):
        R = root_instance(x,y,rows)
        a,b = audit(R)
        print(" root",j,"rows",rows,"removed",edge_list(R),"bad mixed",a,
              "first bad, P(complement)" if a else "min P",b,flush=True)
        if a:
            stats["bad mixed"]+=1
            continue
        z = probe(R,K,12)
        if z is None:
            stats["open"]+=1
            print("  no narrow unsatisfied edge",flush=True)
            continue
        e,opts = z
        if not opts:
            stats["impossible edge"]+=1
            print("  mandatory edge",E[e],"has zero templates",flush=True)
            continue
        children = Counter()
        for M in opts:
            K2 = K|(1<<e)
            z2 = probe(M,K2,0)
            if z2 is not None:
                assert not z2[1]
                outcome = ("impossible edge",E[z2[0]])
            else:
                aa,bb = audit(M)
                outcome = ("bad mixed" if aa else "open",aa)
            children[outcome]+=1
            if len(opts)<=4:
                print("  mandatory",E[e],"extra deletions",edge_list(M&~R),"then",outcome,flush=True)
        print("  branch",E[e],"width",len(opts),"outcomes",dict(children),flush=True)
        stats["open" if any(k[0]=="open" for k in children) else "eliminated at depth two"]+=1
    print("summary",sizes,dict(stats),"seconds",round(time.monotonic()-start,2),flush=True)
```
