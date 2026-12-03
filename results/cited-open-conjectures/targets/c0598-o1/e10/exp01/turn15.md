```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Close the triangle-clean branches by materializing necessary biclique
# members. Propagate actual roles, not just trace masks, down the tree.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(g,m):
    return tuple(a|(((m>>i)&1)<<len(g)) for i,a in enumerate(g))+(m,)

def patterns(k):
    out={}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def e(i,j): return int(abs(p.index(i)-p.index(j))==1)
        key=sum(e(i,j)<<a for a,(i,j) in enumerate(cb(range(k),2)))
        x=sum(e(i,k)<<i for i in range(k))
        if k==5: out.setdefault(key,set()).add(x)
        else: out.setdefault(key,{}).setdefault((e(k,k+1),x),set()).add(sum(e(i,k+1)<<i for i in range(k)))
    return out
P,Q=patterns(5),patterns(4)

def blocks(g,k,tab,I,U):
    for sub in cb(range(len(g)),k):
        key=sum(((g[v]>>w)&1)<<a for a,(v,w) in enumerate(cb(sub,2)))
        if key in tab:
            b=[U]
            for v in sub: b=[x&~I[v] for x in b]+[x&I[v] for x in b]
            yield b,tab[key]

def types(g,D):
    n=len(g); U=(1<<(1<<n))-1
    I=[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
    V=U
    for v in bits(D):
        for w in bits(g[v]): V&=~(I[v]&I[w])
    for b,f in blocks(g,5,P,I,U):
        for x in f: V&=~b[x]
    return V

def structure(g,A,B,pin,inherited):
    n=len(g); D=A|B; X=((1<<n)-1)^D
    T=[]
    for t in bits(types(g,D)):
        T.append((t,0))
        if t&pin or any(g[v]&t for v in bits(t)): continue
        if t&D==B: T.append((t,1))
        if t&D==A: T.append((t,2))
    if inherited is not None:
        m=(1<<(n-1))-1
        T=[(t,c) for t,c in T if (t&m,c) in inherited]
    U=(1<<len(T))-1
    I=[sum(1<<j for j,(t,c) in enumerate(T) if t>>v&1) for v in range(n)]
    K=[sum(1<<j for j,(t,c) in enumerate(T) if c==k) for k in range(3)]
    E=[[U]*len(T) for _ in range(2)]
    for b,f in blocks(g,4,Q,I,U):
        for (edge,x),ys in f.items():
            bad=0
            for y in ys: bad|=b[y]
            if bad:
                for j in bits(b[x]): E[edge][j]&=~bad
    for j,(t,c) in enumerate(T):
        for v in bits(t):
            E[1][j]&=~(I[v] if c or (D>>v)&1 else I[v]&(K[1]|K[2]))
        if c:
            E[1][j]&=~K[c]
            E[0][j]&=~K[3-c]
    co=[a|b|(1<<i) for i,(a,b) in enumerate(zip(*E))]
    required=(A if A.bit_count()>1 else 0)|(B if B.bit_count()>1 else 0)
    ud=sum(1<<v for v in bits(X) if not g[v]&D)
    pr={v:sum(1<<u for u in bits(X) if g[u]&D==1<<v) for v in bits(D)}
    ep={v:sum(1<<j for j,(t,c) in enumerate(T) if not c and t&D==1<<v) for v in bits(D)}
    noD=sum(1<<j for j,(t,c) in enumerate(T) if not c and not t&D)
    def refine(live):
        while True:
            dom=[I[v]&(K[1]|K[2])&live for v in bits(ud)]
            if any(not m for m in dom): return None
            if any(not pr[v] and not ep[v]&live for v in bits(required)): return None
            keep=0
            for j in bits(live):
                t,c=T[j]
                if any(not (m&co[j]) for m in dom): continue
                if not c and not t&D and not E[1][j]&live&(K[1]|K[2]): continue
                if c and not t&ud and not E[1][j]&live&noD: continue
                req=required|(A if c==1 else B if c==2 else 0)
                for v in bits(req):
                    if pr[v]&(~t if c else -1): continue
                    if ep[v]&live&(E[0][j] if c else co[j]): continue
                    break
                else: keep|=1<<j
            if keep==live: return live
            live=keep
    N=[(g[v]|(1<<v))|(I[v]<<n) for v in range(n)]
    N += [t|((e|(1<<j))<<n) for j,((t,c),e) in enumerate(zip(T,E[1]))]
    return T,N,K,refine

@lru_cache(maxsize=12)
def moves(g):
    H=[tuple(bits(row|(1<<v))) for v,row in enumerate(g)]
    C=list(cr(range(len(g)),3))
    J={c:j for j,c in enumerate(C)}
    M=[tuple(sorted({J[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    return C,M

def solve(g,N,L):
    n=len(g); U=((1<<n)-1)|(L<<n)
    C,M=moves(g)
    S=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    rnd=0
    while all(S):
        cache={}
        for s in set(S):
            d=0
            for v in bits(s):
                d|=N[v]
                if d&U==U: break
            cache[s]=d
        dil=[cache[s] for s in S]
        new=[]
        for mv,s in zip(M,S):
            for j in mv:
                s&=dil[j]
                if not s: break
            new.append(s)
        if new==S: return S,-1
        S=new; rnd+=1
    return S,rnd

start=time.monotonic()
for h,split in product((4,6),(False,True)):
    rim=tuple((1<<((i-1)%h))|(1<<((i+1)%h)) for i in range(h))
    a,b=h,h+1; A,B=1<<a,1<<b
    g=add(add(rim,0),A)
    for parity,c in enumerate((0,int(split))):
        g=add(g,sum(1<<v for v in range(parity,h,2))|(A if c else B))
        if c: B|=1<<(len(g)-1)
        else: A|=1<<(len(g)-1)
    D=A|B
    roots=[(g,0)]
    for v in ([a,b] if split else [a]):
        roots=[(add(q,t),pin|(1<<len(q))) for q,pin in roots
               for t in bits(types(q,D)) if t&D==1<<v]
    hist=Counter(); depth=Counter(); unresolved=[]
    def visit(q,A,B,pin,parent,lev,deadline):
        n=len(q)
        if n>15 or time.monotonic()>deadline:
            hist["cut"]+=1
            return False
        depth[n]+=1
        T,N,K,refine=structure(q,A,B,pin,parent)
        L=refine((1<<len(T))-1)
        if L is None:
            hist["structural contradiction"]+=1
            return True
        S,r=solve(q,N,L)
        if r>=0:
            hist["empty",r]+=1
            return True
        # A collection F is required if omitting every member of F is
        # impossible. Test small collections first, including entire fibers.
        seed=(1<<n)-1
        candidates={s>>n for s in S if not(s&seed)}
        candidates.add(L&(K[1]|K[2]))
        candidates.discard(0)
        choices=None
        for F in sorted(candidates,key=lambda x:(x.bit_count(),x)):
            if F.bit_count()>10: continue
            if any((s&seed)==0 and (s>>n)&~F==0 for s in S):
                choices=F
                break
            LL=refine(L&~F)
            if LL is None or solve(q,N,LL)[1]>=0:
                choices=F
                break
        if choices is None:
            hist["no small split"]+=1
            if len(unresolved)<2: unresolved.append((A,B,pin,q,"no split"))
            return False
        hist["split",choices.bit_count()]+=1
        pool={(T[j]) for j in bits(L)}
        closed=True
        for j in bits(choices):
            t,c=T[j]
            ok=visit(add(q,t),A|((1<<n) if c==1 else 0),
                     B|((1<<n) if c==2 else 0),pin,pool,lev+1,deadline)
            if not ok and len(unresolved)<2:
                unresolved.append((A,B,pin,q,(t,c)))
            closed &= ok
        return closed
    verdict=Counter()
    for q,pin in roots:
        if time.monotonic()-start>267:
            verdict["unvisited"]+=1
            continue
        verdict[visit(q,A,B,pin,None,0,min(start+267,time.monotonic()+3.5))]+=1
    print("C",h,"split shores",split,"root verdict",dict(verdict),"nodes",sorted(depth.items()),
          "events",dict(hist),"example unresolved",unresolved[:1],
          "seconds",round(time.monotonic()-start,1),flush=True)
```
