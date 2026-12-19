```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

v,x,y,r = 6,7,8,9
V,X,Y,R = (1<<i for i in (v,x,y,r))
H = 63|R
ALL = (1<<1024)-1
def bits(a):
    while a:
        b=a&-a
        yield b.bit_length()-1
        a^=b
def mask(it): return sum(1<<j for j in it)
def edge(g,i,j):
    g[i]|=1<<j
    g[j]|=1<<i
def p6(g):
    def go(i,L,k):
        return k==6 or any(go(j,L&~g[i],k+1) for j in bits(L&g[i]))
    return any(go(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))
def append(g,m):
    return tuple(a|(((m>>i)&1)<<len(g)) for i,a in enumerate(g))+(m,)
@lru_cache(None)
def sides(n):
    E=list(combinations(range(n),2))
    ans,seen=[],set()
    for b in range(1<<len(E)):
        g=[0]*n
        for d in bits(b): edge(g,*E[d])
        for t in range(1<<n):
            if t.bit_count()<2 or any(not t&~(g[i]|1<<i) for i in bits(t)): continue
            key=tuple(g),t
            if key in seen: continue
            aut=[]
            for f in permutations(range(n)):
                h=[0]*n
                for i in range(n): h[f[i]]=mask(f[j] for j in bits(g[i]))
                kk=tuple(h),mask(f[j] for j in bits(t))
                seen.add(kk)
                if kk==key: aut.append(f)
            ans.append((g,t,aut))
    return ans
def roots(m):
    l=6-m
    for h,(a,t,au) in enumerate(sides(m)):
        for k,(b,w,bu) in enumerate(sides(l)):
            if m==l and k<h: continue
            tr=[]
            for f,e in product(au,bu):
                tr.append([1<<(f[i]*l+e[j]) for i in range(m) for j in range(l)])
                if m==l and h==k:
                    tr.append([1<<(e[j]*l+f[i]) for i in range(m) for j in range(l)])
            seen=set()
            for cross in range(1<<(m*l)):
                if cross in seen: continue
                ds=list(bits(cross))
                seen.update(sum(z[d] for d in ds) for z in tr)
                g=list(a)+[j<<m for j in b]+[0]*4
                for d in ds: edge(g,d//l,m+d%l)
                for i in range(6): edge(g,i,x if i<m else y)
                for i in bits(t|w<<m): edge(g,r,i)
                edge(g,v,x); edge(g,v,y)
                if not p6(g): yield tuple(g)

co=[sum(1<<a for a in range(1024) if a>>j&1) for j in range(10)]
@lru_cache(None)
def cube(S,T):
    a=ALL
    for j in bits(S): a &= co[j] if T>>j&1 else ~co[j]
    return a
subs={k:[mask(I) for I in combinations(range(10),k)] for k in (4,5)}
def ends(g,S):
    if any((g[i]&S).bit_count()>2 for i in bits(S)): return ()
    left=S
    ans=[]
    while left:
        C=0
        Q=left&-left
        while Q:
            C|=Q
            U=0
            for i in bits(Q): U|=g[i]
            Q=U&S&~C
        e=tuple(i for i in bits(C) if (g[i]&C).bit_count()<2)
        if not e or len(ans)==2: return ()
        ans.append(e)
        left &= ~C
    return tuple(ans)
def domains(g):
    ok=ALL
    for S in subs[5]:
        es=ends(g,S)
        if es:
            for t in product(*es): ok &= ~cube(S,mask(t))
    # Rectangles of incompatible base masks for adjacent new vertices:
    # deleting their edge's two ends from an induced P6 leaves one or two paths.
    rectangles={}
    for S in subs[4]:
        es=ends(g,S)
        if not es: continue
        if len(es)==1: pairs=((0,1<<a) for a in es[0])
        else: pairs=((1<<a,1<<b) for a,b in product(*es))
        for a,b in pairs:
            A,B=cube(S,a),cube(S,b)
            rectangles[A]=rectangles.get(A,0)|B
            rectangles[B]=rectangles.get(B,0)|A
    return ok,rectangles

outside_or_not_exclusive=co[v] | (ALL ^ (co[x]^co[y]))
missH=cube(H,0)
def test(g,check=False):
    nbh=[a|1<<j for j,a in enumerate(g)]
    ok,rect=domains(g)
    if check: assert all(bool(ok>>a&1)==(not p6(append(g,a))) for a in range(1024))
    # A new non-gateway touching named H cannot be another exclusive.
    legal=ok&(outside_or_not_exclusive|missH)
    first=[]
    for a,p,q in product((v,x,y),bits(nbh[x]),bits(nbh[y])):
        t=(a,min(p,q),max(p,q))
        if t not in first: first.append(t)
    pred={}
    for i,(a,p,q) in enumerate(first):
        for d,j,k in product(bits(nbh[a]&(V|X|Y)),bits(nbh[p]),bits(nbh[q])):
            D=(1<<d)|(1<<j)|(1<<k)
            pred[D]=pred.get(D,0)|(1<<i)
    attacks=[((1<<a)|(1<<p)|(1<<q)) for a,p,q in first]
    cov=lambda D: __import__('functools').reduce(int.__or__,(nbh[j] for j in bits(D)),0)
    second=[(D,cov(D),cube(D,0),P) for D,P in pred.items()]
    active=(1<<len(first))-1
    def safe_first(forbid):
        return sum(1<<i for i,D in enumerate(attacks) if not D&forbid)
    touch=g[r]&63
    covpairs={(p,q) for p in bits(nbh[x]) for q in bits(nbh[y])
              if ((1<<p)|(1<<q))&touch and not touch&~(nbh[p]|nbh[q])}
    cover=bool(covpairs)
    one=two=0
    survivors=[[] for _ in first]
    def finish(s,L,U,Z,new):
        nonlocal one,two
        one |= L
        K=L
        for D,C,F,P in second:
            if K&P and not U&~C and not (new and not D&s) and not Z&F:
                K &= ~P
                if not K: break
        two |= K
        for i in bits(K): survivors[i].append(s if new else -s-1)
    for j in bits(nbh[r]):
        L=safe_first(nbh[j])
        if L: finish(j,L,nbh[j],legal&co[j],False)
    firsttypes=legal&co[r]
    rectlist=list(rect.items())
    for s in bits(firsttypes):
        L=safe_first(s)
        if not L: continue
        Z=legal if s&V else legal&outside_or_not_exclusive
        for A,B in rectlist:
            if A>>s&1: Z &= ~B
        if check and s%17==0:
            gg=append(g,s)
            for w in range(0,1024,23):
                if not (legal>>w&1) or (not s&V and not (outside_or_not_exclusive>>w&1)): continue
                assert bool(Z>>w&1)==(not p6(append(gg,w|1024)))
        finish(s,L,s,Z,True)
    # Pair-specific joint first replies, each passing all second-round attacks.
    # Joint P6-freeness is checked on the actual graph; distinct new masks may
    # choose either mutual adjacency. Equal masks may identify the witnesses.
    @lru_cache(1024)
    def viable_group(ss):
        ms=sorted(set(s for s in ss if s>=0))
        def dfs(h,i):
            if i==len(ms): return True
            return any(not p6(hh) and dfs(hh,i+1) for extra in range(1<<i)
                       for hh in (append(h,ms[i]|extra<<10),))
        return dfs(g,0)
    joint = two==active
    if joint:
        idx={t:i for i,t in enumerate(first)}
        for p,q in sorted(covpairs):
            lists=[survivors[idx[(a,min(p,q),max(p,q))]] for a in (v,x,y)]
            lists.sort(key=len)
            if not any(viable_group(tuple(sorted(ss))) for ss in product(*lists)):
                joint=False
                break
    return cover,one==active,two==active,joint,min(map(len,survivors))

start=monotonic()
for m in (4,3):
    cnt=Counter()
    examples={}
    for i,g in enumerate(roots(m)):
        cover,one,two,joint,small=test(g,i==0)
        key='cover' if cover else 'no_cover'
        cnt[key,'roots']+=1
        cnt[key,'one']+=one
        cnt[key,'two']+=two
        cnt[key,'two_and_joint']+=joint
        if joint and (key not in examples or examples[key][0]>small):
            examples[key]=(small,g)
        if (i+1)%100==0: print('progress',m,i+1,round(monotonic()-start,1),flush=True)
    print('split',(m,6-m),dict(sorted(cnt.items())),'examples',examples,flush=True)
```

