```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache, reduce
from operator import xor
from math import comb
from time import monotonic

# Independent replay of the two exceptional triple-frame branches.
# Enumerate the ungrouped odd-pair labels directly: no splitting of
# kernel representatives and no reuse of the earlier configuration lists.
start = monotonic()
ALL = (1 << 64) - 1
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
low = [sum(1 << x for x in range(64) if not x & (1 << j)) for j in range(6)]
@lru_cache(maxsize=90000)
def tr(s,x):
    if s in (0,ALL): return s
    for j in bits(x):
        b=1<<j
        s=((s&low[j])<<b)|((s&(ALL^low[j]))>>b)
    return s
def add(D,v,w):
    return tuple(s|(tr(D[k-w],v) if k>=w else 0) for k,s in enumerate(D))
def layers(A,C):
    D=(1,)+(0,)*20
    for v in A: D=add(D,v,1)
    for v in C: D=add(D,v,2)
    return D
def okq(D):
    return ALL^(D[2]|D[10]|D[18])
def norm(S):
    return min(tuple(sorted(x^a for x in S)) for a in set(S))
def affine_group(r):
    for p in permutations(1<<j for j in range(r)):
        g=[0]
        for x in p: g += [y^x for y in g]
        if r==6: yield bytes(g)
        else:
            for v in range(32,64): yield bytes(g+[y^v for y in g])

def odd_sets(D,d,h):
    T=[]
    for j in range(h+1):
        f=0
        if not j%2:
            for w in (4,12,20):
                if w>=j: f |= D[w-j]
            if j%4==2: f=tr(f,d)
        T.append(ALL^f)
    def take(L,x):
        return [v&tr(w,x) for v,w in zip(L,L[1:])]
    def finish(S,L,avail,k):
        if not k:
            yield S
            return
        avail &= L[1]
        if k>=2 and (L[2]&~1).bit_count()<comb(k,2): return
        while avail.bit_count()>=k:
            b=avail&-avail
            avail^=b
            x=b.bit_length()-1
            yield from finish(S+(x,),take(L,x),avail,k-1)
    for rep in (1,2,3):
        if not T[1]&1: break
        T=take(T,0)
        yield from finish((0,)*rep,T,ALL^1,h-rep)

def configs(F,r,h):
    G=list(affine_group(r))
    D=layers(F,())
    pairs=set()
    for c in bits(okq(D)):
        for v in bits(okq(add(D,c,2))):
            if c<v: pairs.add((c,v))
    dirs=set(range(1,64))
    while dirs:
        d=min(dirs)
        dirs.difference_update(g[d] for g in G)
        H=[g for g in G if g[d]==d]
        pool=pairs.copy()
        while pool:
            C=min(pool)
            orb={tuple(sorted((g[C[0]],g[C[1]]))) for g in H}
            pool-=orb
            J=[g for g in H if tuple(sorted((g[C[0]],g[C[1]])))==C]
            found=set()
            for Y in odd_sets(layers(F,C),d,h):
                t=norm(Y)
                if t in found: continue
                found.update(norm(tuple(g[x] for x in Y)) for g in J)
                yield d,C,t

@lru_cache(maxsize=40000)
def diff(S):
    return reduce(int.__or__,(tr(S,x) for x in bits(S)),0)
def switchable(E,O,d,j):
    if j==0: return bool(E or O)
    if not E or not O: return False
    if j==1: return True
    if not (diff(E)&tr(diff(O),d)): return False
    if j==2: return True
    # The four vertices of either parity in a three-switch cube XOR to d.
    if any(not (diff(s)&tr(diff(s),d)) for s in (E,O)): return False
    for e in bits(E):
        for a in bits(O):
            choices=O&tr(E,e^a^d)
            for b in bits(choices):
                if choices&tr(E,e^b^d)&tr(O,a^b^d): return True
    return False

def bans(A,B,Q,d,ns,maxpartial):
    D=layers(A,Q)
    n=len(B)
    @lru_cache(None)
    def out(M):
        if not M: return (1,)
        b=M&-M
        S=out(M^b)
        x=B[b.bit_length()-1]
        return tuple(v|tr(w,x) for v,w in zip(S+(0,),(0,)+S))
    bad=[[] for _ in range(ns+1)]
    for s in range(ns+1):
        for I in range(1<<n):
            j=I.bit_count()
            if not (0<j+s<=maxpartial) or (j+s)%2: continue
            L=out(((1<<n)-1)^I)
            ok=[]
            for odd in (0,1):
                f=0
                for o in range(odd,len(L),2):
                    t=0
                    for w in (4,12,20):
                        k=w-(j+s)//2-o
                        if 0<=k<len(D): t|=D[k]
                    carry=d if (o+odd)%4==2 else 0
                    for v in bits(L[o]): f|=tr(t,v^carry)
                ok.append(ALL^f)
            if s==0:
                # The complementary orientation on precisely these j
                # broken pairs has the same parity. Their sums add to
                # the total of the j full pairs, with the indicated carry.
                x=reduce(xor,(B[i] for i in bits(I)),d if j%4==2 else 0)
                ok=[v&tr(v,x^(d if odd else 0)) for odd,v in enumerate(ok)]
            if not switchable(*ok,d,j): bad[s].append(I)
    return tuple(map(tuple,bad))

@lru_cache(None)
def possible(n,ns,bad):
    def frames(P,r,sums):
        if len(P)==n:
            forbid=[{sums[w] for w in W} for W in bad]
            choices=[v for v in range(32) if v not in P]
            def extra(S,first,L):
                if len(S)==ns: return True
                for i in range(first,len(choices)):
                    x=choices[i]
                    if len(S)>=2 and S[-2]==x: continue
                    nxt=[{0}]
                    for k in range(1,len(L)+1):
                        t={y^x for y in L[k-1]}
                        if t&forbid[k]: break
                        nxt.append(t|(L[k] if k<len(L) else set()))
                    else:
                        if extra(S+(x,),i,nxt): return True
                return False
            return extra((),0,[{0}])
        b=1<<len(P)
        newest=[w^b for w in bad[0] if b<=w<2*b]
        forbidden={sums[w] for w in newest}
        for v in range(min(32,(1<<r)+1)):
            if v not in P and v not in forbidden:
                if frames(P+(v,),r+(v==1<<r),sums+[x^v for x in sums]): return True
        return False
    return frames((0,),0,[0,0])

for m,r,h,ns in [(5,6,5,0),(8,5,6,6)]:
    F=(0,0,0)+tuple(1<<j for j in range(r))
    raw=list(configs(F,r,h))
    print("m",m,"direct ungrouped mixed orbits",len(raw),"seconds",round(monotonic()-start,2),flush=True)
    counts=Counter()
    examples=[]
    for d,C,Y in raw:
        if m==8:
            A,B,Q=F,Y,C
        else:
            # Undo subtraction of a representative of d per pair and
            # twice that representative per quartet across the packing.
            A,B,Q=tuple(y^d for y in Y),F,tuple(x^d for x in C)
        for limit in (4,6,8,10,12):
            bad=bans(A,B,Q,d,ns,limit)
            if not possible(len(B),ns,bad):
                counts[limit]+=1
                if m==5: examples.append((d,C,Y,len(bad[0])))
                break
        else: counts["unexcluded"]+=1
    print("  least maximum number of partial/single terms tested (starting at 4):",
          dict(counts),"m=5 representatives (d, transformed quartets, odd high labels, banned masks):",
          examples,"seconds",round(monotonic()-start,2),flush=True)
```
