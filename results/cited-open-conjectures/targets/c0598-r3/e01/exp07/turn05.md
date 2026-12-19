```python
from itertools import product, permutations, combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic
from random import Random
import numpy as np
from pysat.solvers import Solver

# Close the remaining ternary gap for k=7,8. Target the stronger statement
# that every P8-free survivor in dimensions 6..59 is dominated by four cops.
start = monotonic()
end = start + 268
K = 8
rng = Random(197)
def mask(ds):
    return sum(1 << (x-1) for x in set(ds))
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()
        m ^= z

# Two-distance paths from the preceding run. Recheck rather than assume
# the seed lengths. An equidistant block can be appended to any seed.
seeds = {
    4: "120000000 012000000 001200000 000120000 000012000 000001200 000000120 000000012",
    6: "000001112 000120011 001010201 010210100 102100100 021101000 211000010 110002001",
    8: "000000111200001 000012001100010 000101020100100 001021010001000 010210010010000 102110000000001 021100000000010 211000001000100",
    11: "000000112000001112 000001120001110020 000011200110020100 000112000020101001 001120000101002010 011200000002010101 112000000010100210 120000001100211000",
    13: "000001122000111222 000010212012022011 000120201121201002 001220100212100120 012210000100212210 122100000020021121 221001000211012002 210002010122100201",
    14: "00000111120000111222 00011011200112002012 00101112001022020101 01011120002201121000 10112100000210210210 01110200011100002221 11120000100021102102 11200001012022011010"}
# Exact cost from any verified seed; a mistyped seed is not used.
length = {}
for b, s in seeds.items():
    R = s.split()
    if all(len(x)==len(R[0]) for x in R) and all(
            sum(x!=y for x,y in zip(R[i],R[j])) == b-(j==i+1)
            for i,j in combinations(range(8),2)):
        length[b] = len(R[0])
blocks = [
    (3, [tuple((i//3+m*(i%3))%3 for m in range(3))+(i%3,) for i in range(8)]),
    (4, [tuple((i&j).bit_count()%2 for j in range(1,8)) for i in range(8)]),
    (2, [tuple(int(i==j) for j in range(8)) for i in range(8)])]
for step,R in blocks:
    assert all(sum(x!=y for x,y in zip(u,v))==step for u,v in combinations(R,2))
for b in range(4,61):
    if b in length:
        for step,R in blocks:
            length[b+step] = min(length.get(b+step,9999),length[b]+len(R[0]))

# Concrete weighted slices of at most six ternary coordinates. All path
# clauses are checked against the pairwise distances before reaching SAT.
@lru_cache(None)
def geometry(n):
    V = np.array(list(product(range(3),repeat=n)),dtype=np.uint8)
    supp = np.zeros((len(V),len(V)),dtype=np.uint8)
    reps = {}
    for i in range(n):
        supp |= (V[:,None,i]!=V[None,:,i]).astype(np.uint8) << i
    for v,row in enumerate(V):
        if 2 not in row:
            reps[int(supp[0,v])] = v
    return supp,reps

class Capped(Exception):
    pass

@lru_cache(maxsize=90000)
def support_path(n, sm):
    S,reps = geometry(n)
    lut = np.array([bool(sm>>i&1) for i in range(1<<n)])
    adj = [int.from_bytes(a,'little') for a in np.packbits(lut[S],axis=1,bitorder='little')]
    full = (1<<len(S))-1
    count = 0
    limit = 3500 if n<=5 else 11000
    def dfs(P,avail):
        nonlocal count
        if len(P)==8: return P
        count += 1
        if count>limit: raise Capped
        x=P[-1]
        cand=adj[x]&avail
        if not cand: return
        more=avail&~(adj[x]|(1<<x))
        while cand:
            v=cand&-cand
            ans=dfs(P+(v.bit_length()-1,),more)
            if ans is not None: return ans
            cand^=v
    try:
        for t,v in reps.items():
            if lut[t]:
                P=dfs((0,v),full&~(adj[0]|1))
                if P is not None:
                    e,f=set(),set()
                    for i,j in combinations(range(8),2):
                        (e if j==i+1 else f).add(int(S[P[i],P[j]]))
                    assert all(lut[list(e)]) and not any(lut[list(f)]) and 0 not in f
                    return tuple(e),tuple(f)
    except Capped:
        pass
    return None  # inconclusive, never used to certify path absence

@lru_cache(maxsize=12000)
def weighted(w):
    ds=[0]
    for v in w: ds += [a+v for a in ds]
    by_dist={}
    for i,v in enumerate(ds[1:],1): by_dist[v]=by_dist.get(v,0)|(1<<i)
    return ds,tuple(by_dist.items())

@lru_cache(None)
def slices(d):
    primary=set()
    for n in range(2,7):
        for a in range(1,5):
            for b in range(1,d+1):
                for w in ((a,)*(n-1)+(b,), (1,)*(n-2)+(a,b)):
                    if sum(w)<=d: primary.add(tuple(sorted(w)))
    for n in range(3,7):
        for a in range(1,d//(n-1)+1):
            for b in (a-1,a,a+1,d-(n-1)*a):
                if b>0 and (n-1)*a+b<=d: primary.add(tuple(sorted((a,)*(n-1)+(b,))))
    ordered=sorted(primary,key=lambda w:(max(w)==1 and len(w)==6,
                                         abs(sum(w)-d),len(w),w))
    # Extra slices are only consulted for otherwise unresolved masks.
    extra=set()
    for _ in range(450):
        n=rng.randrange(3,7)
        t=rng.randrange(n,d+1)
        cuts=(0,)+tuple(sorted(rng.sample(range(1,t),n-1)))+(t,)
        extra.add(tuple(sorted(cuts[i+1]-cuts[i] for i in range(n))))
    return ordered+sorted(extra-primary)

def find_path(d,M):
    for w in slices(d):
        if monotonic()>end: return None
        ds,by_dist=weighted(w)
        sm=sum(s for v,s in by_dist if M>>(v-1)&1)
        if not sm or sm==(1<<(1<<len(w)))-2: continue
        P=support_path(len(w),sm)
        if P is not None:
            e,f=(mask(ds[i] for i in t) for t in P)
            assert M&e==e and M&f==0 and e&f==0
            return sum(w),e,f
    return None

@lru_cache(None)
def counts(d):
    return [(a,b,d-a-b) for a in range(d+1) for b in range(a+1)
            if 0<=d-a-b<=b]

def dom(d,M):
    # Three constants plus a fourth word of prescribed symbol counts.
    legal=(M<<1)|1
    bad=[t for t in counts(d) if all(not(legal>>(d-x)&1) for x in t)]
    if not bad: return True
    centers=sorted(counts(d),key=lambda p:p[0]-p[2])
    for C in centers:
        good=True
        for t in bad:
            for T in set(permutations(t)):
                lo=d-sum(min(a,b) for a,b in zip(C,T))
                hi=d-max(0,max(a+b-d for a,b in zip(C,T)))
                span=((1<<(hi+1))-1)^((1<<lo)-1)
                if span & ~legal:
                    good=False
                    break
            if not good: break
        if good: return True
    return False

@lru_cache(None)
def small_words(d):
    return np.array(list(product(range(3),repeat=d)),dtype=np.uint8)

def concrete_dom(d,M):
    if d>9: return False
    V=small_words(d)
    legal=np.array([True]+[bool(M>>(h-1)&1) for h in range(1,d+1)])
    full=(1<<len(V))-1
    def reach(w):
        A=legal[np.count_nonzero(V!=w,axis=1)]
        return int.from_bytes(np.packbits(A,bitorder='little'),'little')
    # Every successful candidate is verified by an exact union, not by sampling robbers.
    pool=[reach(V[i]) for i in rng.sample(range(len(V)),min(220,len(V)))]
    for _ in range(160):
        rem=full&~pool[rng.randrange(len(pool))]
        for j in range(3):
            bs=[(rem&~v) for v in pool]
            if 0 in bs: return True
            if j<2:
                rem=min(rng.sample(bs,min(75,len(bs))),key=int.bit_count)
    return False

prior={}  # (edge distances, chord distances) -> smallest dimension of witness
cleared=[]
unclear={}
for d in range(6,60):
    if monotonic()>end: break
    iters=0
    unknown=[]
    with Solver(name='g3') as sol:
        # All prefix survivors including the two previously budget-unknowns.
        # Prefix zero cannot extend: the ternary P8 at its FIRST allowed
        # distance is obtained by repeating the first (alternating) column.
        prefix=(27,30,31,59,61,62,63)
        for v in range(64):
            if v not in prefix:
                sol.add_clause([(-j if v>>(j-1)&1 else j) for j in range(1,7)])
        for b,L in length.items():
            if 6<=b<=d and L<=d: sol.add_clause([1-b,b])
        for (e,f),t in prior.items():
            if t<=d: sol.add_clause([-i for i in bits(e)]+list(bits(f)))
        sol.set_phases([-i for i in range(1,d+1)])
        while monotonic()<end and sol.solve():
            iters+=1
            M=mask(i for i in sol.get_model() if 1<=i<=d)
            if dom(d,M) or concrete_dom(d,M):
                N=M
                for i in reversed(list(bits(M))):
                    alt=N^(1<<(i-1))
                    if dom(d,alt): N=alt
                sol.add_clause([-i for i in bits(N)])
                continue
            cert=find_path(d,M)
            if cert is not None:
                t,e,f=cert
                prior[e,f]=min(prior.get((e,f),d+1),t)
                sol.add_clause([-i for i in bits(e)]+list(bits(f)))
                continue
            unknown.append(M)
            if len(unknown)>=3: break
            sol.add_clause([(-i if M>>(i-1)&1 else i) for i in range(1,d+1)])
        if not unknown and monotonic()<end:
            assert not sol.solve()
            cleared.append(d)
        else:
            unclear[d]=unknown
    print("d",d,"models",iters,"unresolved",unknown,"path clauses",len(prior),
          "elapsed",round(monotonic()-start,1),flush=True)
print("certified c<=4 for ternary P8-free dimensions:",cleared)
print("unresolved or interrupted:",unclear)
```
