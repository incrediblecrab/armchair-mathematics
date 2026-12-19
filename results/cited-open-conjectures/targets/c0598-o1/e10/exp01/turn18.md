```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
import time

# In a clean-biclique counterexample EVERY cross-shore anchor pair must
# leave a C6, and can leave no C4 or C5 (turns 13,16,17). Impose this
# simultaneously for all choices of anchors, including new members.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(g,m):
    return tuple(x|(((m>>i)&1)<<len(g)) for i,x in enumerate(g))+(m,)

def tab(k):
    out={}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def e(i,j): return int(abs(p.index(i)-p.index(j))==1)
        key=sum(e(i,j)<<a for a,(i,j) in enumerate(cb(range(k),2)))
        x=sum(e(i,k)<<i for i in range(k))
        if k==5: out.setdefault(key,set()).add(x)
        else: out.setdefault(key,{}).setdefault((e(k,k+1),x),set()).add(sum(e(i,k+1)<<i for i in range(k)))
    return out
P,Q=tab(5),tab(4)

def blocks(g,k,tab,I,U):
    for sub in cb(range(len(g)),k):
        key=sum(((g[v]>>w)&1)<<a for a,(v,w) in enumerate(cb(sub,2)))
        if key in tab:
            b=[U]
            for v in sub: b=[x&~I[v] for x in b]+[x&I[v] for x in b]
            yield b,tab[key]

def cycles(g,X):
    found=set()
    def dfs(start,v,seen,avail,d):
        opts=g[v]&avail
        if d>=3:
            found.update(seen|(1<<z) for z in bits(opts&g[start]))
            opts&=~g[start]
        if d<4:
            for z in bits(opts):
                dfs(start,z,seen|(1<<z),avail&~g[v]&~(1<<z),d+1)
    for start in bits(X):
        later=X&~((2<<start)-1)
        for v in bits(later&g[start]):
            dfs(start,v,(1<<start)|(1<<v),later^(1<<v),2)
    return found

def badrim(g,A,B):
    X=((1<<len(g))-1)&~(A|B)
    for cyc in cycles(g,X):
        seen=0
        for z in bits(cyc): seen|=g[z]
        if A&~seen and B&~seen: return True
    return False

# Differential check: chordless C4/C5 finder against subset degrees.
from random import Random
rng=Random(70839)
for _ in range(120):
    g=()
    for i in range(9): g=add(g,rng.randrange(1<<i))
    X=rng.randrange(512)
    direct={sum(1<<z for z in s) for h in (4,5) for s in cb(bits(X),h)
            if all(sum(g[z]>>y&1 for y in s)==2 for z in s)}
    assert cycles(g,X)==direct

def labels(g,A,B,pin,parent,filterrim):
    n=len(g); D=A|B
    if parent is None:
        cand=((t,c) for t in range(1<<n) for c in range(3))
    else:
        cand=((t|(b<<(n-1)),c) for t,c in parent for b in (0,1))
    T=[]
    for t,c in cand:
        if any(g[u]&t for u in bits(t&D)): continue
        if c and (t&pin or t&D!=(B if c==1 else A) or any(g[u]&t for u in bits(t))): continue
        T.append((t,c))
    T.sort()
    U=(1<<len(T))-1
    I=[sum(1<<j for j,(t,c) in enumerate(T) if t>>v&1) for v in range(n)]
    V=U
    for b,f in blocks(g,5,P,I,U):
        for x in f: V&=~b[x]
    out=[]
    for j in bits(V):
        t,c=T[j]
        if filterrim and badrim(add(g,t),A|((1<<n) if c==1 else 0),B|((1<<n) if c==2 else 0)): continue
        out.append((t,c))
    return out

def arena(g,A,B,pin,parent):
    n=len(g); D=A|B; X=((1<<n)-1)^D
    if badrim(g,A,B): return None,"root C4/C5"
    T=labels(g,A,B,pin,parent,True)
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
    required=(A if A.bit_count()>1 else 0)|(B if B.bit_count()>1 else 0)
    ud=sum(1<<v for v in bits(X) if not g[v]&D)
    pr={v:sum(1<<u for u in bits(X) if g[u]&D==1<<v) for v in bits(D)}
    ep={v:sum(1<<j for j,(t,c) in enumerate(T) if not c and t&D==1<<v) for v in bits(D)}
    noD=sum(1<<j for j,(t,c) in enumerate(T) if not c and not t&D)
    ob=[("dom",I[v]&(K[1]|K[2])) for v in bits(ud)]
    ob += [("private",ep[v]) for v in bits(required) if not pr[v]]
    if D.bit_count()==4: ob.append(("fifth",K[1]|K[2]))
    def refine(L):
        co=[a|b|(1<<i) for i,(a,b) in enumerate(zip(*E))]
        while True:
            if any(not m&L for k,m in ob): return None
            keep=0
            for j in bits(L):
                t,c=T[j]
                if any(not m&L&co[j] for k,m in ob): continue
                if not c and not t&D and not E[1][j]&L&(K[1]|K[2]): continue
                if c and not t&ud and not E[1][j]&L&noD: continue
                req=required|(A if c==1 else B if c==2 else 0)
                for v in bits(req):
                    if pr[v]&(~t if c else -1): continue
                    if ep[v]&L&(E[0][j] if c else co[j]): continue
                    break
                else: keep|=1<<j
            if keep==L: return L
            L=keep
    L=refine(U)
    if L is None: return None,"one-type structural exclusion"
    for j in bits(L):
        t,c=T[j]; gg=add(g,t)
        aa=A|((1<<n) if c==1 else 0)
        bb=B|((1<<n) if c==2 else 0)
        for k in bits(L&((2<<j)-1)):
            u,cc=T[k]
            aaa=aa|((2<<n) if cc==1 else 0)
            bbb=bb|((2<<n) if cc==2 else 0)
            for ed in (0,1):
                if not E[ed][j]>>k&1: continue
                if badrim(add(gg,u|(ed<<n)),aaa,bbb):
                    E[ed][j]&=~(1<<k)
                    E[ed][k]&=~(1<<j)
    L=refine(L)
    if L is None: return None,"two-type structural exclusion"
    N=[(g[v]|(1<<v))|((I[v]&L)<<n) for v in range(n)]
    N += [t|(((e&L)|(1<<j))<<n) for j,((t,c),e) in enumerate(zip(T,E[1]))]
    # The residual graph must have a C6. Its 2-core cannot be empty.
    # A type may have arbitrarily many representatives (including one of
    # its own type if an actual edge between two copies is possible).
    for v,w in product(bits(A),bits(B)):
        safe=(((1<<n)-1)|(L<<n))&~(N[v]|N[w])
        cur=safe
        while cur:
            nxt=0
            for z in bits(cur):
                if z<n:
                    hood=N[z]&cur&~(1<<z)
                else:
                    j=z-n
                    hood=(T[j][0]|((E[1][j]&L)<<n))&cur
                if hood>>n or hood.bit_count()>=2: nxt|=1<<z
            if nxt==cur: break
            cur=nxt
        if not cur or (not cur>>n and cur.bit_count()<6): return None,"no residual C6"
    return (T,N,L,[(k,m&L) for k,m in ob]),None

def solve(g,N,L,marks):
    n=len(g); U=((1<<n)-1)|(L<<n)
    H=[tuple(bits(row|(1<<v))) for v,row in enumerate(g)]
    C=list(cr(range(n),3)); J={c:j for j,c in enumerate(C)}
    M=[tuple(sorted({J[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    req=[(J[c],r) for c,r in marks]
    S=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    rnd=0
    while all(S) and all(S[j]>>r&1 for j,r in req):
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
        if new==S: return C,M,req,S,-1
        S=new; rnd+=1
    return C,M,req,S,rnd

h=6; A=320; B=640; pin=3072
g=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
for t in (0,64,21|128,42|320): g=add(g,t)
roots=[g]
for v in (6,7):
    roots=[add(q,t) for q in roots for t,c in labels(q,A,B,0,None,False)
           if not c and t&(A|B)==1<<v]
def canon(q):
    imgs=[]
    for s,j in product((-1,1),range(6)):
        p=[(s*i+j)%6 for i in range(6)]+list(range(6,12))
        if j%2:
            for i in (6,8,10): p[i],p[i+1]=p[i+1],p[i]
        out=[0]*12
        for i,row in enumerate(q): out[p[i]]=sum(1<<p[u] for u in bits(row))
        imgs.append(tuple(out))
    return min(imgs)
roots=Counter(map(canon,roots))
print("C6 opposite-shore anchor-private roots:",len(roots),"orbits,",sum(roots.values()),"labelled",flush=True)
start=time.monotonic(); total=Counter()
for root,mult in roots.items():
    stack=[(root,A,B,pin,None,())]; hist=Counter(); maxn=0; unresolved=None
    while stack and time.monotonic()<start+260:
        q,a,b,p,parent,marks=stack.pop(); n=len(q); maxn=max(n,maxn)
        if n>22:
            hist["order cutoff"]+=1; unresolved=(q,a,b,p,marks)
            break
        ar,reason=arena(q,a,b,p,parent)
        if ar is None:
            hist[reason]+=1
            continue
        T,N,L,ob=ar
        C,M,req,S,r=solve(q,N,L,marks)
        if r>=0:
            hist["trace",r]+=1
            continue
        seed=(1<<n)-1
        game=[(j,s>>n) for j,s in enumerate(S) if not s&seed]
        game += [(j,(S[j]&N[r])>>n) for i,r in req for j in M[i] if not S[j]&N[r]&seed]
        if ob:
            kind,F=min(ob,key=lambda z:(z[1].bit_count(),z[0])); cm=None
        elif game:
            j,F=min(game,key=lambda z:(z[1].bit_count(),z[0])); kind="reply"; cm=C[j]
        else:
            hist["unsplit"]+=1; unresolved=(q,a,b,p,marks)
            break
        pool=tuple(T[j] for j in bits(L))
        hist[kind,F.bit_count()]+=1
        for j in bits(F):
            t,c=T[j]
            stack.append((add(q,t),a|((1<<n) if c==1 else 0),b|((1<<n) if c==2 else 0),
                          p|((1<<n) if kind=="private" else 0),pool,
                          marks+((cm,n),) if cm is not None else marks))
    closed=not stack and unresolved is None
    total[closed]+=mult
    print("private masks",root[-2]&1023,root[-1]&2047,"mult",mult,"closed",closed,
          "events",dict(hist),"max order",maxn,"unresolved",unresolved,
          "elapsed",round(time.monotonic()-start,1),flush=True)
print("labelled verdicts",dict(total))
```
