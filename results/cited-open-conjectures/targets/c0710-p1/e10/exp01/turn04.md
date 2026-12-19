```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction as F
from math import gcd, isqrt
from base64 import b85decode, b85encode
from zlib import decompress, compress
from array import array
import numpy as np

def unpack(s, n, expected):
    b = decompress(b85decode(s))
    assert len(b) == (n+7)//8
    a = [(b[k//8] >> (k%8)) & 1 for k in range(n)]
    assert sum(a) == expected
    return a

rlist = [(0,a,D-a,D) for D in range(3,56) for a in range(1,(D+1)//2)
         if gcd(a,D)==1]
rf = unpack("c-jFw0L1^levUTnSzYybm`bN@s-xgBvV!?W5DTv<UbvVn4rm!Jnlgk)23P=m>^KqhJc36LLKrAIVN)nr0}?GP7Z(",len(rlist),208)
rect = {s for s,v in zip(rlist,rf) if v}
rect.update([(0,1,50,51),(0,1,26,27),(0,1,25,26)])
slist = [(0,i,j,D-j,D-i,D) for D in range(3,56)
         for i,j in combinations(range(1,(D+1)//2),2) if gcd(D,i,j)==1]
sf = unpack("c-mD`F-sgl6fRQdH(Ze-LJ+}55R+@{Y=mfH6^jdLg4*4Ii%t`?5wA(GusBH(3kg>o=Fr8PPCFOD<UEtjf+7m;?m#X&+|A8=d9%ADmtmO4d%X93-+ONWfGPZcI7>_g4SJ1(%k^GxfF%x{#7zt-kmew;mk<PdOP<Dp^0vWsg2FPi-%T<{tffUrRJ@Pr;QoW}F4+32b#I|~$}Au`nEadAF!W^ZZd7UfB!=o4Jfla`px_mwkF6N#QcJ1Qn8?#2Jxz~e)uzWu!ka@tJN!(^n{3!Y3%pCwQc{3loK)nV5aeA5yng=p0?esTY+WCRLEa<;ue{2Lwe2do(&I9o1MV{lVabH_3BW*qyZkEl3)e9<=r@ZS!4;GpI~$zRVEJO<;m&fsb9y#e?w+F_??0-MR`Ie)z&XO!5?s+bA`3jYvPOk_<B5cVuP{^`dlRcK5<doHEQQ-QU@zMyEll^X_^>=LBZ$QpSbpz+1aER~Xk3&U6qC_BC0Twj-$T?9HQUG?Y|p1<dGg7<Iig4{=w@F)$GyFgce&j<a88-XQ)l^G?9A3w#LYiajW(1Ew<AiW?`fzTV)fAe4q>-%f6Fs2(V8JthTy>;fj~lY",len(slist),4643)
def rev(S):
    return tuple(S[-1]-v for v in reversed(S))
def sq(n):
    return n >= 0 and isqrt(n)**2 == n
def mask(S):
    return sum(1 << i for i in S)
def unmask(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m ^= v
def norm(S):
    S = sorted(S)
    m = S[0]
    g = gcd(*(j-m for j in S))
    return tuple((j-m)//g for j in S),m,g

unknown = {(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),
           (0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11)}
unknown |= {rev(s) for s in unknown}
short = {(0,)+s for s in combinations(range(1,12),4)
         if gcd(*s)==1 and (0,)+s not in unknown}
special = (0,13,24,33,49)
logged = {(0,1,15,38,52,53),(0,1,2,51,53,54),(0,1,3,51,52,54)}
sext = {s for s,v in zip(slist,sf) if v}
def copies(shapes):
    E = set()
    for s in shapes:
        for d in range(1,55//s[-1]+1):
            m = mask(d*i for i in s)
            E.update(m << j for j in range(56-d*s[-1]))
    return E
classes = [("quartet", copies(rect)),("known quintet",copies(short|{special,rev(special)})),
           ("named sextet",copies(logged|{rev(s) for s in logged})),
           ("equal-sum sextet",copies(sext))]
edges = set.union(*(E for name,E in classes))
window = {}
for length,cap in [(4,3),(10,4),(12,5),(15,5),(22,6),
                   (26,7),(35,8),(40,9),(51,10),(52,11)]:
    for d in range(1,55//cap+1):
        for r in range(d):
            seq = tuple(range(r,56,d))
            for j in range(max(1,len(seq)-length+1)):
                w = mask(seq[j:j+length])
                if w.bit_count()>cap:
                    window[w] = min(window.get(w,cap),cap)

inside = mask(range(5,51))
blocks = [(0,)+s for k in (2,3) for s in combinations(range(1,5),k)
          if not any(set(range(j,j+4)) <= {0,*s} for j in (0,1))]
surv, obs = [],Counter()
for L,R in combinations_with_replacement(blocks,2):
    f = mask(L) | mask(55-i for i in R)
    if any((f & ~(((1<<51)-1)<<j)).bit_count()<3 for j in range(6)):
        continue
    for name,E in classes:
        if any(f&e==e for e in E):
            obs[name] += 1
            break
    else:
        surv.append((L,R,f))
assert len(surv)+sum(obs.values()) == 41
print("boundary first obstruction",dict(obs),"survivors",[(l,r) for l,r,f in surv],flush=True)

def interiors(fixed):
    A = inside
    E = set()
    for e in edges:
        if e & ~(fixed|inside):
            continue
        t = e & inside
        if not t:
            return array("Q")
        if t & (t-1):
            E.add(t)
        else:
            A &= ~t
    C = {}
    for w,cap in window.items():
        limit = cap-(fixed&w).bit_count()
        t = w & A
        if limit<0:
            return array("Q")
        if limit==0:
            A &= ~t
        elif limit<t.bit_count():
            C[t] = min(C.get(t,limit),limit)
    unconditional = [0]*56
    hyper = [defaultdict(int) for i in range(56)]
    cardinal = [defaultdict(int) for i in range(56)]
    for e in E:
        if e & ~A:
            continue
        last = 1 << (e.bit_length()-1)
        prev = e ^ last
        i = prev.bit_length()-1
        early = prev ^ (1<<i)
        if early:
            hyper[i][early] |= last
        else:
            unconditional[i] |= last
    for t,limit in C.items():
        t &= A
        if t.bit_count()<=limit:
            continue
        for i in unmask(t):
            lo = t & ((1<<i)-1)
            hi = t & ~((2<<i)-1)
            if hi and lo.bit_count()>=limit-1:
                if limit==1:
                    unconditional[i] |= hi
                else:
                    cardinal[i][lo,limit-1] |= hi
    H = [list(v.items()) for v in hyper]
    C = [[(lo,k,hi) for (lo,k),hi in v.items()] for v in cardinal]
    out = array("Q")
    def dfs(P,A,k):
        if k==1:
            while A:
                v = A & -A
                out.append(fixed|P|v)
                A ^= v
            return
        while A.bit_count()>=k:
            v = A & -A
            A ^= v
            i = v.bit_length()-1
            rest = A & ~unconditional[i]
            for lo,hi in H[i]:
                if P & lo == lo:
                    rest &= ~hi
            for lo,n,hi in C[i]:
                if (P & lo).bit_count()>=n:
                    rest &= ~hi
            if rest.bit_count()>=k-1:
                dfs(P|v,rest,k-1)
    dfs(0,A,13-fixed.bit_count())
    return out

P = [(i,j,i+j,i*j) for i,j in combinations(range(56),2)]
groups = defaultdict(set)
for n,(i,j,s,p) in enumerate(P):
    for k,l,r,v in P[n+1:]:
        B = s-r
        if not B or i in (k,l) or j in (k,l):
            continue
        H = p-v
        if B<0:
            B,H = -B,-H
        d = gcd(B,H)
        B,H = B//d,H//d
        V = (B*i-H)*(B*j-H)
        if V>0 and sq(V):
            groups[H,B,isqrt(V)].update(((i,j),(k,l)))

def fits(x,S):
    p,d = x.as_integer_ratio()
    if not p:
        return all(sq(S[1]*i) for i in S)
    return all(sq(p*(p+d*i)) for i in S)

@lru_cache(None)
def slopes(T):
    sets = []
    if T in short:
        vals = [F(a,q) for q,a in [(24,1),(120,1),(8,1),(24,25),(120,49),(40,1),(168,1)]]
        sets.append({x for v in vals for x in (v,-v-T[-1]) if fits(x,T)})
    if T in (special,rev(special)):
        vals = {F(49,24),F(-49)}
        sets.append(vals if T==special else {-v-T[-1] for v in vals})
    for J in combinations(T,4):
        K,m,g = norm(J)
        if K in rect:
            vals = [F(0),F(-K[-1])] if all(sq(n) for n in K) else []
            sets.append({g*v-m for v in vals if fits(g*v-m,T)})
    return None if not sets else tuple(set.intersection(*sets))

trip = []
pullstat = Counter()
wins = set()
for (H,B,U),pairs in groups.items():
    for pp in combinations(sorted(pairs),3):
        S = tuple(sorted(i for pair in pp for i in pair))
        T,m,g = norm([-2*U,2*U]+[B*(i+j)-2*H for i,j in pp])
        xs = slopes(T)
        h,u = F(H,B),F(U,B)
        roots = [(True,-h)]
        if xs is not None:
            for v in xs:
                t = (g*v-m)/B
                D = t*t-4*u*u
                if sq(D.numerator) and sq(D.denominator):
                    e = F(isqrt(D.numerator),isqrt(D.denominator))
                    roots.extend((False,z-h) for z in {(t+e)/2,(t-e)/2})
                else:
                    pullstat["nonsquare discriminant"] += 1
        for singular,x in roots:
            p,d = x.as_integer_ratio()
            a,q = (p*p,p*d) if p else (0,55)
            if not all(sq(a+q*i) for i in (*S,0,55)):
                pullstat["singular original failure" if singular else "regular original failure"] += 1
                continue
            hits = tuple((i,isqrt(a+q*i)) for i in range(56) if sq(a+q*i))
            pullstat["endpoint-compatible",len(hits)] += 1
            if len(hits)>=13:
                wins.add((a,q,hits))
        trip.append((mask(S),min(T,rev(T)),xs is not None,pp,h,u))
assert len(trip)==3064
print("global number of triples with a complete induced list:",sum(row[2] for row in trip),
      "pullback outcomes:",dict(pullstat),"wins:",sorted(wins),flush=True)

cover = Counter()
stats = Counter()
examples = {}
for idx,(L,R,f) in enumerate(surv):
    raw = interiors(f)
    M = np.frombuffer(raw,dtype=np.uint64)
    for v in raw[:10]:
        assert v.bit_count()==13 and v&f==f
        assert not any(v&e==e for e in edges)
        assert all((v&w).bit_count()<=n for w,n in window.items())
    byshape = {}
    dead = np.zeros(len(M),dtype=bool)
    for s,T,solved,pp,h,u in trip:
        if s & ~(inside|f):
            continue
        hit = (M & np.uint64(s))==np.uint64(s)
        if not hit.any():
            continue
        if T in byshape:
            byshape[T] |= hit
        else:
            byshape[T] = hit
        if solved:
            assert not wins
            dead |= hit
        else:
            examples.setdefault(T,(pp,str(h),str(u),tuple(unmask(int(M[hit][0])))))
    anyhit = np.zeros(len(M),dtype=bool)
    for T,v in byshape.items():
        anyhit |= v
        cover[T] += int((v & ~dead).sum())
    counts = dict(old=len(M),excluded=int(dead.sum()),unresolved=int((anyhit & ~dead).sum()),
                  no_triple=int((~anyhit).sum()))
    assert counts["old"] == sum(n for k,n in counts.items() if k!="old")
    stats.update(counts)
    print("case",idx,L,R,counts,flush=True)
    if 0<len(M)<=60:
        print("all old-sieve masks (hex bit i=index i):"," ".join(f"{n:x}" for n in raw))
    elif len(M):
        print("example lacking any triple:", next((tuple(unmask(int(v))) for v in M[~anyhit][:1]),None))
print("totals",dict(stats))
print("prioritized unresolved shapes: unique surviving mask coverage and witnesses")
for T,n in cover.most_common(25):
    if n:
        print(T,n,examples[T])
```
