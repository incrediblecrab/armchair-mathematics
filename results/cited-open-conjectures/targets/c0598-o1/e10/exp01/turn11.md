```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
import time

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(g,m):
    return tuple(x|(((m>>i)&1)<<len(g)) for i,x in enumerate(g))+(m,)

def p6(g):
    def dfs(v,avail,k):
        opt=g[v]&avail
        if k==5: return bool(opt)
        return any(dfs(i,avail&~g[v],k+1) for i in bits(opt))
    return any(dfs(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))

def tab(k):
    out={}
    for path in permutations(range(6)):
        if path[0]>path[-1]: continue
        def e(i,j): return int(abs(path.index(i)-path.index(j))==1)
        key=sum(e(i,j)<<a for a,(i,j) in enumerate(cb(range(k),2)))
        x=sum(e(i,k)<<i for i in range(k))
        if k==5: out.setdefault(key,set()).add(x)
        else: out.setdefault(key,{}).setdefault((e(k,k+1),x),set()).add(
                sum(e(i,k+1)<<i for i in range(k)))
    return out
P,Q=tab(5),tab(4)

def blocks(g,k,T,I,U):
    for sub in cb(range(len(g)),k):
        key=sum(((g[v]>>w)&1)<<a for a,(v,w) in enumerate(cb(sub,2)))
        if key in T:
            b=[U]
            for v in sub: b=[x&~I[v] for x in b]+[x&I[v] for x in b]
            yield b,T[key]

@lru_cache(None)
def raw(n):
    U=(1<<(1<<n))-1
    return U,[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

def types(g):
    U,I=raw(len(g))
    V=U
    for b,f in blocks(g,5,P,I,U):
        for x in f: V&=~b[x]
    return V

def seeds(h):
    full=(1<<h)-1
    base=add(add(tuple((1<<((i-1)%h))|(1<<((i+1)%h)) for i in range(h)),0),1<<h)
    maps=[tuple(sum(1<<((sg*i+j)%h) for i in bits(m)) for m in range(1<<h))
          for sg in (-1,1) for j in range(h)]
    anchors=(2,3,1,3)
    V=types(base)
    colors={m:tuple(c for c in range(4) if (V>>(m|(anchors[c]<<h)))&1)
            for m in range(1,full+1)}
    usable=[m for m in colors if colors[m]]
    def cover(ms=(),u=0,j=0):
        if u==full:
            if all(ms<=tuple(sorted(g[m] for m in ms)) for g in maps): yield ms
            return
        for k in range(j,len(usable)):
            m=usable[k]
            if not m&~u: continue
            ls=ms+(m,)
            for i,t in enumerate(ls):
                priv=t
                for l,q in enumerate(ls):
                    if l!=i: priv&=~q
                if not priv: break
            else: yield from cover(ls,u|m,k+1)
    for ms in cover():
        w=len(ms)
        perms={tuple(ms.index(g[m]) for m in ms) for g in maps if {g[m] for m in ms}==set(ms)}
        pairs=list(cb(range(w),2))
        for cs in product(*(colors[m] for m in ms)):
            ims=[(tuple(cs[i]^s for i in p),p) for p in perms for s in (0,2)]
            if any(im<cs for im,p in ims): continue
            stab=[p for im,p in ims if im==cs]
            def extend(g,j,E):
                if j==w:
                    code=tuple(E[i,k] for i,k in pairs)
                    if all(code<=tuple(E[tuple(sorted((p[i],p[k])))] for i,k in pairs) for p in stab):
                        A=(1<<h)|sum(1<<(h+2+i) for i,c in enumerate(cs) if c<2)
                        B=(2<<h)|sum(1<<(h+2+i) for i,c in enumerate(cs) if c>=2)
                        yield g,A,B
                    return
                force=sum(1<<i for i in range(j) if cs[i]//2!=cs[j]//2)
                for a in range(1<<j):
                    if a&force!=force: continue
                    gg=add(g,ms[j]|(anchors[cs[j]]<<h)|(a<<(h+2)))
                    if not p6(gg):
                        yield from extend(gg,j+1,{**E,**{(i,j):(a>>i)&1 for i in range(j)}})
            yield from extend(base,0,{})

def matrices(g,T):
    n=len(g)
    U=(1<<len(T))-1
    I=[sum(1<<j for j,t in enumerate(T) if t>>v&1) for v in range(n)]
    E=[[U]*len(T) for _ in range(2)]
    for b,f in blocks(g,4,Q,I,U):
        for (edge,x),ys in f.items():
            bad=0
            for y in ys: bad|=b[y]
            if bad:
                ok=~bad
                for j in bits(b[x]): E[edge][j]&=ok
    return I,E

def moves(g):
    H=[tuple(bits(row|(1<<v))) for v,row in enumerate(g)]
    C=list(cr(range(len(g)),3))
    J={c:j for j,c in enumerate(C)}
    M=[tuple(sorted({J[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    return C,M

def solve(C,M,N,U):
    S=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    rnd=0
    while all(S):
        cache={}
        for s in set(S):
            d=0
            for z in bits(s):
                d|=N[z]
                if (d&U)==U: break
            cache[s]=d
        dil=[cache[s] for s in S]
        new=[]
        for mv,s in zip(M,S):
            for j in mv:
                s&=dil[j]
                if not s: break
            new.append(s)
        if new==S: return -1
        S=new
        rnd+=1
    return rnd

start=time.monotonic()
for h in (4,5,6):
    hist=Counter()
    shapes=Counter()
    examples={}
    for g,A,B in seeds(h):
        n=len(g); D=A|B
        T=list(bits(types(g)))
        I,E=matrices(g,T)
        P0=[j for j,t in enumerate(T) if t&D==1<<h]
        P1=[j for j,t in enumerate(T) if t&D==2<<h]
        need0=A.bit_count()>1
        need1=B.bit_count()>1
        assert need0
        # The anchors have no rim neighbors, hence their private neighbors
        # are exterior. All other marked biclique members already have a
        # private rim vertex relative to this partial biclique.
        choices=([(i,j) for i in P0 for j in P1 if ((E[0][i]|E[1][i])>>j)&1]
                 if need1 else [(i,) for i in P0])
        key=(A.bit_count(),B.bit_count())
        shapes[key]+=1
        if not choices:
            hist["no joint private witnesses"]+=1
            continue
        # For a type t to be present, it must coexist, pairwise, with
        # one whole tuple of anchor-private choices. This relaxation
        # also allows t itself to be one of the chosen representatives.
        co=[a|b|(1<<i) for i,(a,b) in enumerate(zip(*E))]
        possible=0
        for ch in choices:
            possible |= co[ch[0]] if len(ch)==1 else co[ch[0]]&co[ch[1]]
        # If t is an additional member of the marked biclique, it is
        # nonadjacent to both private anchors' witnesses. Test this before
        # allowing t to dominate a vertex missed by the partial biclique.
        pd=0
        for ch in choices:
            mask=E[0][ch[0]]
            for j in ch[1:]: mask&=E[0][j]
            pd |= mask
        pd &= sum(1<<j for j,t in enumerate(T) if t&A==A or t&B==B)
        F=sum(1<<j for j,t in enumerate(T) if t&D)&possible
        L=F|sum(1<<j for j in bits(possible&~F) if E[1][j]&pd)
        N=[(g[v]|(1<<v))|(I[v]<<n) for v in range(n)]
        N += [t|((e|(1<<j))<<n) for j,(t,e) in enumerate(zip(T,E[1]))]
        C,M=moves(g)
        r=solve(C,M,N,((1<<n)-1)|(L<<n))
        f=r if L==F else solve(C,M,N,((1<<n)-1)|(F<<n))
        hist[r,f]+=1
        if r>=0 or f>=0:
            examples.setdefault((r,f),(A,B,g))
    print("rim",h,"shore sizes/count",sorted(shapes.items()),"general/full marked biclique first empty round (-1=fixed point)",dict(hist),
          "first examples",examples,"seconds",round(time.monotonic()-start,1),flush=True)
```
