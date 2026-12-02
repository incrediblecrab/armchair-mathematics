```python
from itertools import combinations, permutations, product
from math import comb, prod
from operator import mul
from time import monotonic
from collections import defaultdict
import numpy as np

# Test whether the observed separators certify ALL integer excess vectors.
# For a chain, remember the last partial subset in each class before that
# class becomes full. This expands chain sums in prod_i binom(m_i,t_i),
# with 0 <= t_i < cap_i. Shift afterward to binom(m_i-cap_i,s_i).
start = monotonic()
seps = {
    9: [(1,1),(1,4),(1,16)],
    10: [(1,1),(1,8),(1,32)],
    11: [(1,1),(1,2),(1,8),(1,64)],
    12: [(1,1),(1,4),(1,16),(1,128)],
    13: [(1,1),(1,2),(1,8),(1,32),(1,128)],
    14: [(1,1),(1,2),(1,8),(1,32),(1,256)],
    15: [(2,1),(1,1),(1,4),(1,16),(1,64),(1,512)]
}

def reps(equal):
    out = set()
    for P in combinations((1,2,3,4),2):
        for Q in combinations((2,3,4,5),2):
            orb = []
            for mid in permutations((2,3,4)):
                for swap in range(1+equal):
                    p = (0,5 if swap else 1,*mid,1 if swap else 5)
                    v = tuple(tuple(sorted(p[i] for i in D)) for D in (P,Q))
                    orb.append(v[::-1] if swap else v)
            out.add(min(orb))
    return sorted(out)

def geometry(a,b,P,Q):
    def val(S,D,p):
        t = S & D
        return (0,2,4 if t==p else 3,4,4)[t.bit_count()]
    pm,qm = (sum(1<<(i-1) for i in pair) for pair in (P,Q))
    c = [a*val(s,15,pm)+b*val(s,30,qm) for s in range(32)]
    u = tuple(c[1<<i] for i in range(5))
    shape = tuple(v+1 for v in u)
    grid = np.indices(shape,dtype=np.int16)
    rank = np.full(shape,c[31],dtype=np.int16)
    for s in range(32):
        z = np.full(shape,c[s],dtype=np.int16)
        for i in range(5):
            if not (s>>i)&1:
                z += grid[i]
        np.minimum(rank,z,out=rank)
    flat = np.ones(shape,dtype=bool)
    for i in range(5):
        lo,hi = [slice(None)]*5,[slice(None)]*5
        lo[i],hi[i] = slice(None,-1),slice(1,None)
        flat[tuple(lo)] &= rank[tuple(lo)] < rank[tuple(hi)]
    lift = np.ix_(*(np.minimum(np.arange(2*v),v) for v in u))
    return u,rank[lift].ravel().tolist(),flat[lift].ravel().tolist()

def ranked_row(a,b,P,Q):
    u,ranks,flats = geometry(a,b,P,Q)
    K = min(15,4*(a+b))
    bits = 4+(K+2)*(3+(2*sum(u)).bit_length())
    B = 1<<bits
    split = bits*(K+2)
    mod = 1<<split
    low,half = mod-1,mod//2
    ext = tuple(2*v for v in u)
    step = tuple(prod(ext[i+1:]) for i in range(5))
    smallstep = tuple(prod(u[i+1:]) for i in range(5))
    key = [[(j%v)*s for j in range(2*v)] for v,s in zip(u,smallstep)]
    choose = [[comb(g,f) for f in range(g)] for g in range(max(u))]
    cols = [[0]*prod(ext) for _ in range(5)]
    S = [[0]*prod(u) for _ in range(K)]

    # A_fg=(-1)^d [d+1]_B. Solve the same chain recurrence from
    # the bottom row: W_g=(-1)^rk(g) (A^-1)_{0g}(B).
    # Lifted coordinate j<u denotes a partial subset of size j;
    # u+t denotes full with binomial-basis index t. A partial f inside
    # fixed partial g has multiplicity C(g,f); inside full marked t its
    # multiplicity is delta_{f,t} because C(m,f) is the basis vector f.
    for idx,g in enumerate(product(*(range(v) for v in ext))):
        k = ranks[idx]
        if k >= K:
            continue
        tail = [0]*6
        for i in range(4,-1,-1):
            v,gi,st = u[i],g[i],step[i]
            z = tail[i+1]
            if gi >= v:
                z += cols[i][idx-v*st]
            elif gi:
                z += sum(map(mul,choose[gi],cols[i][idx-gi*st:idx:st]))
            tail[i] = z
        packed = 0
        if flats[idx]:
            if k == 0:
                assert idx == 0
                w = 1
            else:
                U = tail[0] & low
                if U >= half:
                    U -= mod
                V = (tail[0]-U)>>split
                assert V % (1<<(bits*(K-k))) == 0
                num = U-((V>>(bits*(K-k)))<<bits)
                w,rem = divmod(num,B-1)
                assert rem == 0
            packed = w+(w<<(split+bits*(K-k)))
            t = sum(v[j] for v,j in zip(key,g))
            S[k][t] += w
        for i in range(5):
            cols[i][idx] = tail[i+1]+packed
    return u,K,bits,S

def shift(z,u):
    arr = np.array(z,dtype=object).reshape(u)
    for i,v in enumerate(u):
        A = np.moveaxis(arr,i,0)
        old = A.copy()
        for d in range(1,v):
            A[:-d] += comb(v,d)*old[d:]
    return arr.ravel().tolist()

def digits(z,bits,r):
    B = 1<<bits
    out = []
    for _ in range(r):
        w = z & (B-1)
        if w >= B//2:
            w -= B
        out.append(w)
        z = (z-w)>>bits
    assert z == 0 and out == out[::-1]
    return out

def gamma(h):
    n = len(h)-1
    out = []
    for j in range(n//2+1):
        out.append(h[j]-sum(c*comb(n-2*i,j-i) for i,c in enumerate(out)))
    return out

def margins(G,r):
    d = len(G)-1
    ans = [G[-1]]
    for j,(n,v) in enumerate(seps[r],1):
        z,powv = G[-1],1
        for c in G[-2::-1]:
            powv *= v
            z = -n*z+c*powv
        ans.append((-1)**(d-j)*z)
    return ans+[G[0]]

stats = defaultdict(lambda: [0,0,0,0,0,None])
firstbad = {}
rank9_sample = [304519359,83009770379,1763662787403,9057560515240,
                15239996910668,9057560515240,1763662787403,83009770379,304519359]

def run():
    for a,b in [(1,2),(1,3),(2,2)]:
        for P,Q in reps(a==b):
            if monotonic()-start > 261:
                print("cutoff before",a,b,P,Q,flush=True)
                return
            u,K,bits,S = ranked_row(a,b,P,Q)
            B = 1<<bits
            ones = [(B**(j+1)-1)//(B-1) for j in range(K)]
            for r in range(9,K+1):
                # Eliminate the top term W_top in (A^-1 Z)_{0,top}:
                # H_r=(-1)^(r+1) sum_{rk(f)<r} W_f [r-rk(f)]_B.
                h = [0]*prod(u)
                for k in range(r):
                    fact = (-1)**(r+1)*ones[r-k-1]
                    for i,w in enumerate(S[k]):
                        if w:
                            h[i] += fact*w
                h = shift(h,u)
                if (a,b,P,Q,r)==(1,2,(1,2),(2,3),9):
                    e = (0,1,3,7,15)
                    chk = sum(z*prod(comb(x,j) for x,j in zip(e,t))
                              for z,t in zip(h,product(*(range(v) for v in u))))
                    assert digits(chk,bits,r)==rank9_sample
                s = stats[r]
                s[0] += 1
                bad = False
                for i,z in enumerate(h):
                    if not z:
                        assert i != 0
                        continue
                    s[1] += 1
                    G = gamma(digits(z,bits,r))
                    vals = margins(G,r)
                    if i == 0:
                        assert min(vals)>0
                        s[5] = min(vals) if s[5] is None else min(s[5],min(vals))
                    if min(vals)<0:
                        bad = True
                        s[2] += 1
                        if r not in firstbad:
                            firstbad[r] = (a,b,P,Q,np.unravel_index(i,u),G,vals)
                    if min(vals)==0:
                        s[3] += 1
                s[4] += int(bad)
            print("finished",a,b,P,Q,"seconds",round(monotonic()-start,1),flush=True)

run()
print("rank: templates, nonzero Newton polynomials, with negative margin,"
      " with minimum margin zero, templates failing, smallest base margin")
for r,s in sorted(stats.items()):
    print(r,s)
for r,w in sorted(firstbad.items()):
    print("first separator obstruction (NOT a counterexample)",r,w)
```
