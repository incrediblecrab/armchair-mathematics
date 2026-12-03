```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Give missing domination and genuine private-neighbor obligations priority
# over another game split. This prevents a chain of copied biclique vertices
# from being added while their private neighbors are still missing.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def add(g,m):
    return tuple(x|(((m>>i)&1)<<len(g)) for i,x in enumerate(g))+(m,)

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

def types(g,A,B,pin,parent):
    n=len(g); D=A|B
    if parent is None:
        cand=((m,c) for m in range(1<<n) for c in range(3))
    else:
        cand=((m,c) for t,c in parent for m in (t,t|(1<<(n-1))))
    T=[]
    for t,c in cand:
        if any(g[d]&t for d in bits(t&D)): continue
        if c and (t&pin or t&D!=(B if c==1 else A) or any(g[u]&t for u in bits(t))): continue
        T.append((t,c))
    T.sort()
    U=(1<<len(T))-1
    I=[sum(1<<j for j,(t,c) in enumerate(T) if t>>v&1) for v in range(n)]
    V=U
    for b,f in blocks(g,5,P,I,U):
        for x in f: V&=~b[x]
    return [T[j] for j in bits(V)]

def arena(g,A,B,pin,parent):
    T=types(g,A,B,pin,parent)
    n=len(g); D=A|B; X=((1<<n)-1)^D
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
    ob=[("dom",I[v]&(K[1]|K[2])) for v in bits(ud)]
    ob += [("private",ep[v]) for v in bits(required) if not pr[v]]
    # Turn 16 excluded every clean four-vertex dominating biclique.
    if D.bit_count()==4: ob.append(("fifth",K[1]|K[2]))
    L=U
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
        if keep==L: break
        L=keep
    N=[(g[v]|(1<<v))|((I[v]&L)<<n) for v in range(n)]
    N += [t|(((e&L)|(1<<j))<<n) for j,((t,c),e) in enumerate(zip(T,E[1]))]
    return T,N,L,K,[(k,m&L) for k,m in ob]

@lru_cache(maxsize=8)
def moves(g):
    H=[tuple(bits(row|(1<<v))) for v,row in enumerate(g)]
    C=list(cr(range(len(g)),3))
    J={c:j for j,c in enumerate(C)}
    M=[tuple(sorted({J[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    return C,J,M

def solve(g,N,L,marks):
    n=len(g); U=((1<<n)-1)|(L<<n)
    C,J,M=moves(g)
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

def reps(h,split):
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
               for t,c in types(q,A,B,pin,None) if not c and t&D==1<<v]
    def relabel(q,sg,j):
        p=[(sg*i+j)%h for i in range(h)]+list(range(h,len(q)))
        if j%2:
            p[h+2],p[h+3]=p[h+3],p[h+2]
            if split:
                p[h],p[h+1]=p[h+1],p[h]
                p[h+4],p[h+5]=p[h+5],p[h+4]
        out=[0]*len(q)
        for v in range(len(q)): out[p[v]]=sum(1<<p[u] for u in bits(q[v]))
        return tuple(out)
    result=Counter(min(relabel(q,s,j) for s in (-1,1) for j in range(h)) for q,pin in roots)
    return A,B,roots[0][1],result

start=time.monotonic()
for h,split in [(6,True),(4,False),(4,True),(6,False)]:
    A,B,pin,roots=reps(h,split)
    tally=Counter(); hist=Counter(); maxn=0; ex=None
    for root,mult in roots.items():
        deadline=min(start+265,time.monotonic()+12)
        stack=[(root,A,B,pin,None,())]
        closed=True
        while stack and time.monotonic()<deadline:
            g,a,b,p,parent,marks=stack.pop()
            n=len(g); maxn=max(maxn,n)
            if n>16:
                hist["order cut"]+=1; closed=False
                continue
            ar=arena(g,a,b,p,parent)
            if ar is None:
                hist["structure"]+=1
                continue
            T,N,L,K,ob=ar
            C,M,req,S,r=solve(g,N,L,marks)
            if r>=0:
                hist["trace",r]+=1
                continue
            seed=(1<<n)-1
            if ob:
                kind,F=min(ob,key=lambda z:(z[1].bit_count(),z[0]))
                cmark=None
            else:
                gs=[(j,s>>n) for j,s in enumerate(S) if not s&seed]
                gs += [(j,(S[j]&N[r])>>n) for i,r in req for j in M[i] if not S[j]&N[r]&seed]
                cand=[(f.bit_count(),0,"reply",f,C[j]) for j,f in gs]
                ds=L&(K[1]|K[2])
                if ds and solve(g,N,L&~ds,marks)[-1]>=0:
                    cand.append((ds.bit_count(),1,"member",ds,None))
                if not cand:
                    hist["no split"]+=1; closed=False
                    continue
                _,_,kind,F,cmark=min(cand)
            hist[kind,F.bit_count()]+=1
            pool=tuple(T[j] for j in bits(L))
            for j in bits(F):
                t,c=T[j]
                stack.append((add(g,t),a|((1<<n) if c==1 else 0),b|((1<<n) if c==2 else 0),
                              p|((1<<n) if kind=="private" else 0),pool,
                              marks+((cmark,n),) if cmark is not None else marks))
        if stack: hist["time cut"]+=len(stack); closed=False
        tally[closed]+=mult
        if not closed and ex is None:
            ex=(root,mult,stack[-1][:4] if stack else None)
    print("C",h,"split",split,"orbits",len(roots),"labelled verdicts",dict(tally),"max order",maxn,
          "events",dict(hist),"example",ex,"sec",round(time.monotonic()-start,1),flush=True)
```
