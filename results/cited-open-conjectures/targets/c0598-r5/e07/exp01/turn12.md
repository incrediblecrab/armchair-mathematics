```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Sharpen the four-contact test. If each Q-triple has just one WINNING
# position, the four positions form a K4 (all Q-triples can switch).
# Unlike requiring unique private neighbors, this permits other private
# vertices: exclude them only at the particular Q-triple where they lose.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def add(G,m):
    return tuple(v|(((m>>i)&1)<<len(G)) for i,v in enumerate(G))+(m,)

e5=list(combinations(range(5),2))
def pathcode(p):
    E={tuple(sorted(e)) for e in zip(p,p[1:])}
    return sum((e in E)<<i for i,e in enumerate(e5)),E
pat={}
ring={}
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    c,E=pathcode(p)
    pat.setdefault(c,set()).add(sum(((i,5) in E)<<i for i in range(5)))
for p in permutations(range(5)):
    ring[pathcode(p)[0]]=(1<<p[0])|(1<<p[-1])

@lru_cache(None)
def coord(n):
    f=(1<<(1<<n))-1
    return tuple((f//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

@lru_cache(None)
def avoid(n,s):
    a=(1<<(1<<n))-1
    for j in bits(s): a &= ~coord(n)[j]
    return a

@lru_cache(None)
def projections(n):
    out=[]
    for t in combinations(range(n-1),4):
        s=t+(n-1,)
        out.append((s,sum(1<<j for j in s),
                    tuple((s[i],1<<s[j],1<<k) for k,(i,j) in enumerate(e5))))
    return out

@lru_cache(None)
def embed(s,m):
    return sum(1<<s[j] for j in bits(m))

@lru_cache(None)
def bad(n,s,c):
    B=0
    for m in pat[c]:
        a=avoid(n,embed(s,31^m))
        for j in bits(m): a &= coord(n)[s[j]]
        B|=a
    return B

@lru_cache(maxsize=6000)
def extensions(G):
    n=len(G)
    if n==4: return (1<<16)-2
    lo=(1<<(n-1))-1
    A=extensions(tuple(x&lo for x in G[:-1]))
    A |= A<<(1<<(n-1))
    for s,sm,pr in projections(n):
        c=sum(w for i,b,w in pr if G[i]&b)
        if c in pat: A &= ~bad(n,s,c)
    return A

@lru_cache(None)
def allowed(n,strict):
    if not strict: return (1<<(1<<n))-1
    a=0
    for i,j in combinations(range(4),2):
        a |= coord(n)[i]&coord(n)[j]
    return a

def cycle_demands(G,A):
    n=len(G)
    demands=[]
    for s in combinations(range(n),5):
        c=sum(((G[s[i]]>>s[j])&1)<<k for k,(i,j) in enumerate(e5))
        if c not in ring: continue
        sm=sum(1<<j for j in s)
        ends=embed(s,ring[c])
        for j in range(s[-1]+1,n):
            if G[j]&sm != ends: continue
            h=sm|(1<<j)
            dom=h
            for i in bits(h): dom |= G[i]
            if dom==(1<<n)-1:
                v=A&avoid(n,h)
                demands.append((v.bit_count(),('C6',h),v))
    return demands

O=tuple(tuple(j for j in range(4) if j!=i) for i in range(4))
initial=tuple((O[i],4+i) for i in range(4))
def inspect(G,req,strict):
    n=len(G)
    A=extensions(G)&allowed(n,strict)
    candidates=cycle_demands(G,A)
    empty=next((k for size,k,B in candidates if not size),None)
    if empty: return ('dominating cycle',empty),[],()
    ms=list(bits(A))
    ix={m:n+i for i,m in enumerate(ms)}
    world=(1<<(n+len(ms)))-1
    named=(1<<n)-1
    R=[v|1<<i for i,v in enumerate(G)]+[m|1<<ix[m] for m in ms]
    for m in ms:
        u=ix[m]
        for j in bits(m): R[j]|=1<<u
        together=A&(extensions(add(G,m))>>(1<<n))
        for v in bits(together): R[u]|=1<<ix[v]
    C=list(combinations_with_replacement(range(n),3))
    ci={c:i for i,c in enumerate(C)}
    cn=[tuple(bits(row|(1<<i))) for i,row in enumerate(G)]
    moves=[tuple({ci[tuple(sorted(d))] for d in product(*(cn[j] for j in c))}) for c in C]
    T=[world&~(R[x]|R[y]|R[z]) for x,y,z in C]
    for i,c in enumerate(O): T[ci[c]] &= 1<<(4+i)
    @lru_cache(maxsize=1500)
    def reach(B):
        v=0
        for j in bits(B):
            v|=R[j]
            if v==world: break
        return v
    for depth in range(1000):
        for c,r in req:
            if not (T[ci[c]]>>r&1):
                return ('game',depth,c,r),[],()
        if 0 in T: return ('empty opening',depth,C[T.index(0)]),[],()
        nb=[reach(B) for B in T]
        U=[]
        for i,v in enumerate(T):
            for d in moves[i]:
                v &= nb[d]
                if not v: break
            U.append(v)
        if U==T: break
        T=U
    else: raise AssertionError
    for c,r in req:
        for d in moves[ci[c]]:
            outs=R[r]&T[d]
            assert outs
            if outs&named: continue
            B=sum(1<<ms[j-n] for j in bits(outs))
            candidates.append((B.bit_count(),('move',r,C[d]),B))
    candidates.sort()
    out=[]
    seen=set()
    for sz,k,B in candidates:
        key=(k[-1] if k[0]=='move' else None,B)
        if key not in seen:
            seen.add(key)
            out.append((sz,k,B))
    return None,out,(depth,len(ms),sum(x.bit_count() for x in T))

def seed(z):
    G=[0]*4
    for j,(a,b) in enumerate(combinations(range(4),2)):
        if z>>j&1:
            G[a]|=1<<b
            G[b]|=1<<a
    G=tuple(G)
    for i in range(4):
        m=(1<<i)|(((1<<i)-1)<<4)
        assert extensions(G)>>m&1
        G=add(G,m)
    return G

def branch(G,req,strict,info,depth,width,end,stats):
    if info[0]: return info[0]
    if not depth: return False
    for size,k,B in info[1][:width]:
        leaves=[]
        for m in bits(B):
            if monotonic()>end: return None
            H=add(G,m)
            nxt=req+((k[2],len(G)),) if k[0]=='move' else req
            child=inspect(H,nxt,strict)
            stats[('child inspected',len(H))]+=1
            if child[0]: stats[child[0][0]]+=1
            val=branch(H,nxt,strict,child,depth-1,width,end,stats)
            if val is None: return None
            if val is False: break
            leaves.append((m,val))
        else:
            return ('branch',k,tuple(leaves))
    return False

work=[]
start=monotonic()
for z in (30,63,7,15,31):
    G=seed(z)
    for strict in (False,True):
        data=inspect(G,initial,strict)
        print("Q",z,"unique",("private" if strict else "winning"),"root kill",data[0],
              "fixed (depth,types,states)",data[2],"unmet domain sizes",
              dict(sorted(Counter(sz for sz,k,B in data[1]).items())),flush=True)
        if not data[0]: work.append((z,G,strict,data))
for z,G,strict,data in work:
    stats=Counter()
    end=min(start+275,monotonic()+max(2,255//max(1,len(work))))
    proof=branch(G,initial,strict,data,1,len(data[1]),end,stats)
    if proof is False:
        proof=branch(G,initial,strict,data,2,5,end,stats)
    if proof is False:
        proof=branch(G,initial,strict,data,3,3,end,stats)
    print("Q",z,"strict",strict,"proof",repr(proof)[:6000],"work",dict(stats),flush=True)
```
