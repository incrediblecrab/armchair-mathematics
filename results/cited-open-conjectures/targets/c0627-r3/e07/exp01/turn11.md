```python
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from operator import xor
from time import monotonic

# Independent audit of m=5. Normalize the NINE offset-pair labels
# affinely before introducing any quartet. This also tests whether
# the 31,005-subkernel obstruction really needs words of weight 6 or 8.
start = monotonic()
ALL = (1 << 64)-1
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
low=[sum(1<<x for x in range(64) if not x&(1<<i)) for i in range(6)]
@lru_cache(maxsize=90000)
def tr(s,x):
    if s in (0,ALL): return s
    for i in bits(x):
        z=1<<i
        s=((s&low[i])<<z)|((s&(ALL^low[i]))>>z)
    return s
def layers(A,C):
    D=[1]+[0]*20
    for v,w in [(v,1) for v in A]+[(v,2) for v in C]:
        for k in range(20,w-1,-1): D[k]|=tr(D[k-w],v)
    return D

def bases(K):
    if len(K)==1: return [()]
    if len(K)==2: return [(next(iter(K-{0})),)]
    assert len(K)==4
    return list(permutations(sorted(K-{0}),2))
def sig(rows,i):
    return sum(((w>>i)&1)<<j for j,w in enumerate(rows))
roots={}
for mult in (1,2,3):
    n=10-mult
    for r in (5,6):
        if r+1>n or n*(n-1)//2>2**r-1: continue
        F=[0]+[1<<i for i in range(r)]
        for extra in combinations(sorted(set(range(1<<r))-set(F)),n-len(F)):
            S=F+list(extra)
            if len({a^b for a,b in combinations(S,2)})!=n*(n-1)//2: continue
            K={w for w in range(1<<n) if not w.bit_count()%2
               and not reduce(xor,(S[i] for i in bits(w)),0)}
            for mark in range(n) if mult>1 else [-1]:
                key=(mult,r,min(tuple(sorted((sig(T,i),i==mark) for i in range(n)))
                                for T in bases(K)))
                roots.setdefault(key,(S,K,mark))

def group(S,K,mark,r):
    n=len(S)
    base=bases(K)[0]
    def cells(T):
        D=defaultdict(list)
        for i in range(n): D[sig(T,i),i==mark].append(i)
        return D
    X=cells(base)
    G=[]
    for T in bases(K):
        Y=cells(T)
        if any(len(X[c])!=len(Y[c]) for c in X): continue
        for perm in product(*(permutations(Y[c]) for c in X)):
            p=[-1]*n
            for src,dst in zip(X.values(),perm):
                for i,j in zip(src,dst): p[i]=S[j]
            g=[0]
            for i in range(r): g += [x^p[0]^p[i+1] for x in g]
            assert all(g[x]^p[0]==y for x,y in zip(S,p))
            if r==6: G.append(bytes(g))
            else:
                G.extend(bytes(g+[x^v for x in g]) for v in range(32,64))
    return list(set(G))

def quartet_reps(B,G):
    result=set()
    def rec(C,H):
        if len(C)==4:
            result.add(min(tuple(sorted(g[x] for x in C)) for g in G))
            return
        D=layers(B,C)
        allowed=ALL^(D[2]|D[10]|D[18])
        while allowed:
            z=allowed&-allowed
            x=z.bit_length()-1
            allowed &= ~sum(1<<v for v in {g[x] for g in H})
            if not C or x>C[-1]:
                rec(C+(x,),[g for g in H if g[x]==x])
    rec((),G)
    return result

def norm(A):
    return min(tuple(sorted(x^a for x in A)) for a in A)
def split(B,C,G):
    GC=[g for g in G if tuple(sorted(g[x] for x in C))==C]
    seen=set()
    result=set()
    for i,j in combinations(C,2):
        U=tuple(v for v in C if v not in (i,j))
        def free(skip):
            D=layers(B,[v for v in C if v not in skip])
            return ALL^(D[2]|D[10]|D[18])
        e0,f0,g0=free((i,j)),free((i,)),free((j,))
        for d in range(1,64):
            if (d,U) in seen: continue
            seen.update((g[d],tuple(sorted(g[x] for x in U))) for g in GC)
            e=tr(e0,d)
            e &= tr(e,i^d)
            e &= tr(e,j^d)
            f=tr(f0,d)&tr(f0,i)
            g=tr(g0,d)&tr(g0,j)
            for y in bits(e):
                for z in bits(f&tr(g,y)):
                    # Undo the temporary subtraction of d per pair.
                    A=norm((d,i,y^d,y^j,z^d))
                    Q=tuple(sorted(x^d for x in U))
                    result.add((d,Q,A))
    return result

configs=[]
for (mult,r,_),(S,K,mark) in roots.items():
    B=tuple(S+([S[mark]]*(mult-1) if mult>1 else []))
    G=group(S,K,mark,r)
    Cset=quartet_reps(B,G)
    raw=set()
    for C in Cset: raw.update(split(B,C,G))
    final=set()
    for d,Q,A in raw:
        best=min((g[d],tuple(sorted(g[x] for x in Q))) for g in G)
        amin=min(norm(tuple(g[x] for x in A)) for g in G
                 if (g[d],tuple(sorted(g[x] for x in Q)))==best)
        final.add((*best,amin))
    for d,Q,A in final: configs.append((B,d,Q,A))
    print("B",B,"quartet orbits",len(Cset),"mixed orbits",len(final),flush=True)

words=[w for w in range(1,512) if w.bit_count() in (4,6,8)]
ws=set(words)
codes=set()
for a,b,c in combinations(words,3):
    L=(a,b,c,a^b,a^c,b^c,a^b^c)
    if all(x in ws for x in L): codes.add(tuple(sorted(L)))
assert len(codes)==31005
by={w:bytearray((len(codes)+7)//8) for w in words}
for k,L in enumerate(sorted(codes)):
    for w in L: by[w][k//8]|=1<<(k%8)
by={w:int.from_bytes(a,"little") for w,a in by.items()}
full=(1<<len(codes))-1

def audit(B,d,Q,A):
    D=layers(A,Q)
    @lru_cache(None)
    def sums(M):
        if not M: return (1,)
        b=M&-M
        S=sums(M^b)
        x=B[b.bit_length()-1]
        return tuple(v|tr(w,x) for v,w in zip(S+(0,),(0,)+S))
    def diff(S):
        p=0
        for x in bits(S): p|=tr(S,x)
        return p
    allowed=[full]*3
    steps=[]
    for j in (4,6,8):
        bans=[0]*3
        for I in (w for w in words if w.bit_count()==j):
            L=sums(511^I)
            X=reduce(xor,(B[i] for i in bits(I)),d if j%4==2 else 0)
            bad=[False]*3
            for odd in (0,1):
                e=ALL
                for o in range(odd,len(L),2):
                    carry=d if (o+odd)%4==2 else 0
                    for target in (4,12,20):
                        k=target-j//2-o
                        if not 0<=k<len(D): continue
                        for v in bits(L[o]): e &= ~tr(D[k],v^carry)
                bad[0] |= not e
                e &= tr(e,X^(d if odd else 0))
                bad[1] |= not e
                p=diff(e)
                bad[2] |= not (p&tr(p,d))
            for k,fail in enumerate(bad):
                if fail:
                    bans[k]+=1
                    allowed[k] &= ~by[I]
        steps.append((tuple(bans),tuple(x.bit_count() for x in allowed)))
    return tuple(steps)

profiles=Counter(audit(*cfg) for cfg in configs)
print("independent affine-root census",len(roots),"roots,",len(configs),"mixed orbits")
for key,n in profiles.items():
    print("orbits",n,"(masks banned, subkernels left), at weights 4,6,8;",
          "tests = nonempty, complementary endpoints, four-switch identity:",key)
assert all(key[-1][1][-1]==0 for key in profiles)
print("seconds",round(monotonic()-start,2))
```
