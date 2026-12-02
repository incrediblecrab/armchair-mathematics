```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from math import comb, prod
from time import monotonic
import numpy as np

# Extend the all-excess certificate to every positive integer weight pair
# in ranks 9..15. Only a+b <= 7 can require five distinct coordinates:
# if 2(a+b) >= r, every subset meeting {2,3,4} has capacity r.
start = monotonic()
seps = {
    9: [(1,1),(1,4),(1,16)], 10: [(1,1),(1,8),(1,32)],
    11: [(1,1),(1,2),(1,8),(1,64)],
    12: [(1,1),(1,4),(1,16),(1,128)],
    13: [(1,1),(1,2),(1,8),(1,32),(1,128)],
    14: [(1,1),(1,2),(1,8),(1,32),(1,256)],
    15: [(2,1),(1,1),(1,4),(1,16),(1,64),(1,512)]
}
def reps(a,b):
    ans = set()
    for P in combinations((1,2,3,4),2):
        for Q in combinations((2,3,4,5),2):
            orb = []
            for mid in permutations((2,3,4)):
                for swap in range(1+(a==b)):
                    p = (0,5 if swap else 1,*mid,1 if swap else 5)
                    pair = tuple(tuple(sorted(p[i] for i in D)) for D in (P,Q))
                    orb.append(pair[::-1] if swap else pair)
            ans.add(min(orb))
    return sorted(ans)

def cap5(a,b,P,Q,K):
    def val(s,D,p):
        t = s&D
        return (0,2,4 if t==p else 3,4,4)[t.bit_count()]
    p,q = (sum(1<<(i-1) for i in pair) for pair in (P,Q))
    return [min(K,a*val(s,15,p)+b*val(s,30,q)) for s in range(32)]

def cap3(a,b,K):
    w = (2*a,K,2*b)
    return [min(K,sum(v for i,v in enumerate(w) if s>>i&1)) for s in range(8)]

bits = 224
B = 1<<bits
def symbolic_rows(c,K):
    n = len(c).bit_length()-1
    u = tuple(c[1<<i] for i in range(n))
    shape = tuple(v+1 for v in u)
    grid = np.indices(shape,dtype=np.int16)
    rank = np.full(shape,K,dtype=np.int16)
    for s,cs in enumerate(c):
        if cs == K:
            continue
        z = np.full(shape,cs,dtype=np.int16)
        for i in range(n):
            if not (s>>i)&1:
                z += grid[i]
        np.minimum(rank,z,out=rank)
    flat = np.ones(shape,dtype=bool)
    for i in range(n):
        lo,hi = [slice(None)]*n,[slice(None)]*n
        lo[i],hi[i] = slice(None,-1),slice(1,None)
        flat[tuple(lo)] &= rank[tuple(lo)] < rank[tuple(hi)]

    ext = tuple(2*v for v in u)
    step = tuple(prod(ext[i+1:]) for i in range(n))
    lift = np.ix_(*(np.minimum(np.arange(2*v),v) for v in u))
    allowed = np.flatnonzero((rank[lift] < K).ravel())
    gg = np.unravel_index(allowed,ext)
    raw = tuple(np.minimum(x,v) for x,v in zip(gg,u))
    keys = np.ravel_multi_index(tuple(x%v for x,v in zip(gg,u)),u)
    ranks,flags = rank[raw].tolist(),flat[raw].tolist()
    choose = [[comb(g,f) for f in range(g)] for g in range(max(u))]
    cols = {}
    S = [defaultdict(int) for _ in range(K)]
    # Keep two exact sums separately; polynomial coefficients are packed at
    # B. The total absolute chain contribution per coefficient is bounded by
    # 2^(K+1) npoints^K * 2^K, with npoints <= 2 sum(u) <= 150.
    for idx,g,k,yes,t in zip(allowed.tolist(),zip(*(x.tolist() for x in gg)),
                             ranks,flags,keys.tolist()):
        L,V = [0]*(n+1),[0]*(n+1)
        for i in range(n-1,-1,-1):
            v,j,st = u[i],g[i],step[i]
            lo,hi = L[i+1],V[i+1]
            if j >= v:
                x,y = cols[idx-v*st][i]
                lo += x
                hi += y
            else:
                for pos,fac in zip(range(idx-j*st,idx,st),choose[j]):
                    x,y = cols[pos][i]
                    lo += fac*x
                    hi += fac*y
            L[i],V[i] = lo,hi
        w = 0
        if yes:
            if k == 0:
                assert idx == 0
                w = 1
            else:
                off = bits*(K-k)
                assert V[0] % (1<<off) == 0
                w,rem = divmod(L[0]-((V[0]>>off)<<bits),B-1)
                assert rem == 0
            S[k][t] += w
        w2 = w<<(bits*(K-k))
        cols[idx] = tuple((L[i+1]+w,V[i+1]+w2) for i in range(n))
    return u,S

def coefficient_array(u,S,r):
    h = np.zeros(prod(u),dtype=object)
    for k in range(r):
        fac = (-1)**(r+1)*((B**(r-k)-1)//(B-1))
        for t,w in S[k].items():
            h[t] += fac*w
    arr = h.reshape(u)
    for i,v in enumerate(u):
        # The lower size bound for this rank is min(v,r), even when
        # several ranks share a row computation at a larger cutoff K.
        base = min(v,r)
        view = np.moveaxis(arr,i,0)
        old = view.copy()
        for d in range(1,min(v-1,base)+1):
            view[:-d] += comb(base,d)*old[d:]
    return h

def margins(z,r):
    h = []
    for _ in range(r):
        y = z & (B-1)
        if y >= B//2:
            y -= B
        h.append(y)
        z = (z-y)>>bits
    assert z == 0 and h == h[::-1]
    G = []
    for j in range((r-1)//2+1):
        G.append(h[j]-sum(v*comb(r-1-2*i,j-i) for i,v in enumerate(G)))
    d = len(G)-1
    vals = [G[-1]]
    for j,(p,q) in enumerate(seps[r],1):
        v,t = G[-1],1
        for g in G[-2::-1]:
            t *= q
            v = g*t-p*v
        vals.append((-1)**(d-j)*v)
    return vals+[G[0]],G

def make_tasks():
    yield ("crosscheck",1,2,(1,2),(2,3)),cap5(1,2,(1,2),(2,3),12),12,[9]
    for s in (5,6,7):
        for a in range(1,s//2+1):
            b = s-a
            for P,Q in reps(a,b):
                yield ("five",a,b,P,Q),cap5(a,b,P,Q,15),15,range(2*s+1,16)
    # Weights larger than 8 are indistinguishable from 8 after truncation.
    for a in range(1,9):
        for b in range(a,9):
            K = min(15,2*(a+b))
            if K >= 9:
                yield ("three",a,b),cap3(a,b,K),K,range(9,K+1)

def run():
    stats = defaultdict(lambda: [0,0,0,0,None])
    firstbad = {}
    lastgroup = None
    for desc,c,K,rs in make_tasks():
        if monotonic()-start > 264:
            print("CUTOFF before",desc,flush=True)
            break
        group = desc[:3]
        if group != lastgroup:
            print("starting",group,"elapsed",round(monotonic()-start,1),flush=True)
            lastgroup = group
        u,S = symbolic_rows(c,K)
        for r in rs:
            h = coefficient_array(u,S,r)
            if desc[0]=="crosscheck":
                e = (0,1,3,7,15)
                sample = sum(h[i]*prod(comb(x,j) for x,j in zip(e,np.unravel_index(i,u)))
                             for i in np.flatnonzero(h))
                assert margins(sample,9)[1] == [
                    304519359,80573615507,1271694552309,2745124989295,486790952954]
            st = stats[desc[0],r]
            st[0] += 1
            assert h[0]
            for i in np.flatnonzero(h):
                vals,G = margins(h[i],r)
                mn = min(vals)
                st[1] += 1
                st[2] += int(mn < 0)
                st[3] += int(mn == 0)
                if i == 0:
                    assert mn > 0
                    st[4] = mn if st[4] is None else min(st[4],mn)
                if mn < 0 and (desc[0],r) not in firstbad:
                    firstbad[desc[0],r] = (desc,np.unravel_index(i,u),G,vals)
    print("regime/rank: templates, nonzero Newton polynomials, negative minimum,"
          " zero minimum, smallest base margin",flush=True)
    for k,v in sorted(stats.items()):
        print(k,v)
    for k,v in sorted(firstbad.items()):
        print("separator obstruction, not a counterexample",k,v)
run()
```
