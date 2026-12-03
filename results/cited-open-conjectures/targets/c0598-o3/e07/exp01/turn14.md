```python
from itertools import combinations as C, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter

# Minimize and independently verify the two terminal K5 certificates.
# In particular, test whether simple vertex exchanges suffice instead of
# imposing the nonclique-five exclusion on arbitrary five-sets.
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def U(xs):
    a=0
    for x in xs: a|=x
    return a

def add(A,t):
    return [q|((t>>i&1)<<len(A)) for i,q in enumerate(A)]+[t]

def connected(A,z):
    a=z&-z
    while True:
        b=a|(U(A[u] for u in bits(a))&z)
        if a==b: return a==z
        a=b

def ispath(A,S):
    z=sum(1<<u for u in S)
    return sorted((A[u]&z).bit_count() for u in S)==[1,1,2,2,2,2] and connected(A,z)

def bad(p,t,off):
    return (p.bit_count()==1 and not p&t and
            (t.bit_count()==1 or off and t.bit_count()==2))

def proj(A,S):
    return tuple(sum((A[u]>>v&1)<<i for i,v in enumerate(S)) for u in S)

@lru_cache(None)
def onext(A):
    return tuple(t for t in range(32) if ispath(add(A,t),range(6)))

@lru_cache(None)
def twoext(A):
    return tuple((t,q&15,q>>4) for t in range(16) for q in onext(tuple(add(A,t))))

def classify(S,hit,full):
    g=[full]
    for v in S:
        g=[a&~hit[v] for a in g]+[a&hit[v] for a in g]
    return g

def palette(B,off):
    n=len(B)
    tr=[t for t in range(1,1<<n) if t&31 and all(not (t>>v&1) or
        not (bad(t&31,B[v]&31,off) or bad(B[v]&31,t&31,off)) for v in range(5,n))]
    def hits(ts):
        return [sum(1<<i for i,t in enumerate(ts) if t>>v&1) for v in range(n)]
    hit=hits(tr); allT=(1<<len(tr))-1; live=allT
    for S in C(range(n),5):
        pat=onext(proj(B,S))
        if pat:
            g=classify(S,hit,allT)
            for a in pat: live&=~g[a]
    tr=[tr[i] for i in bits(live)]
    hit=hits(tr); allT=(1<<len(tr))-1
    rel=[[allT for _ in tr] for _ in (0,1)]
    for S in C(range(n),4):
        pat=twoext(proj(B,S))
        if pat:
            g=classify(S,hit,allT)
            for a,b,e in pat:
                for i in bits(g[a]): rel[e][i]&=~g[b]
    col={s:sum(1<<i for i,t in enumerate(tr) if t&31==s) for s in range(1,32)}
    for s,ms in col.items():
        avoid=U(a for q,a in col.items() if bad(s,q,off) or bad(q,s,off))
        for i in bits(ms): rel[1][i]&=~avoid
    return tr,hit,rel,col

def derive(B,data,rule):
    tr,hit,rel,col=data; n=len(B); full=(1<<n)-1; live=(1<<len(tr))-1
    cl=[q|(1<<i) for i,q in enumerate(B)]
    if not rule: return live,[]
    req=[]
    for S in C(range(n),4):
        if rule==1 and max(S)>=5: continue
        z=sum(1<<u for u in S); dom=U(cl[v] for v in S)
        avoid=live&~U(hit[u] for u in S)
        clique=all(B[u]&z==z^(1<<u) for u in S)
        for i,t in enumerate(tr):
            if dom|t!=full or (clique and t&z==z): continue
            reach=t&z
            for _ in range(3): reach|=U(B[v] for v in bits(reach))&z
            if reach==z: req.append((i,avoid&rel[0][i],S))
    hist=[]
    while True:
        dead=U(1<<i for i,opt,S in req if not opt&live)&live
        if not dead: break
        hist.append(dead.bit_count()); live&=~dead
    return live,hist

def game(B,data,live,off,domain):
    tr,hit,rel,col=data; n=len(B); full=(1<<n)-1
    cl=[q|(1<<i) for i,q in enumerate(B)]
    closed=[q|(a<<n) for q,a in zip(cl,hit)]
    closed.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(tr,rel[1])))
    cs=list(C(domain,3))
    moves=[[j for j,d in enumerate(cs) if any(all(cl[u]>>v&1 for u,v in zip(c,p))
            for p in permutations(d))] for c in cs]
    safe=[(full|(live<<n))&~U(closed[u] for u in c) for c in cs]
    for i,c in enumerate(cs):
        if off and max(c)<5:
            vacancy=31^sum(1<<u for u in c)
            safe[i]&=(col[vacancy]<<n)|sum(1<<v for v in range(5,n) if B[v]&31==vacancy)
    hist=[]
    while True:
        hist.append(sum(s.bit_count() for s in safe))
        pre={s:U(closed[r] for r in bits(s)) for s in set(safe)}
        new=[]
        for s,js in zip(safe,moves):
            for j in js: s&=pre[safe[j]]
            new.append(s)
        if not all(new):
            i=new.index(0)
            eliminated={}
            for r in bits(safe[i]):
                j=next(j for j in moves[i] if not closed[r]&safe[j])
                eliminated[cs[j]]=eliminated.get(cs[j],0)+1
            return True,hist+[sum(s.bit_count() for s in new)],cs[i],eliminated
        if new==safe: return False,hist,None,{}
        safe=new

def instance(kind,mask):
    B=[31^(1<<i) for i in range(5)]
    pv={}
    for i in bits(mask):
        pv[i]=len(B); B=add(B,1<<i)
    if kind=='private-doubleton':
        B=add(B,3|(1<<pv[4]))
        mobile=list(range(5))+[len(B)-1]
    else:
        a=len(B); B=add(add(B,3),12|(1<<a))
        mobile=list(range(5))+[a,a+1]
    assert not any(ispath(B,S) for S in C(range(len(B)),6))
    return B,mobile

for kind in ('private-doubleton','disjoint-doubletons'):
    off=kind=='disjoint-doubletons'
    sym=[p for p in permutations(range(5)) if
         ({frozenset(p[:2]),frozenset(p[2:4])}=={frozenset((0,1)),frozenset((2,3))}
          if off else set(p[:2])=={0,1} and p[4]==4)]
    result=Counter(); good=[]
    for m in range(32):
        if not off and not m&16: continue
        if m!=min(sum(1<<p[u] for u in bits(m)) for p in sym): continue
        B,dom=instance(kind,m); data=palette(B,off)
        for rule in ([0] if off else [0,1,2]):
            live,dead=derive(B,data,rule)
            win,hist,c,strategy=game(B,data,live,off,dom)
            result[(m.bit_count(),rule,win)]+=1
            if win:
                good.append((m.bit_count(),rule,m,len(data[0]),live.bit_count(),dead,
                             hist,c,strategy,B))
    print(kind,'case counts',dict(sorted(result.items())),flush=True)
    for rule in ([0] if off else [0,1,2]):
        choices=[v for v in good if v[1]==rule]
        if choices:
            print('smallest successful bank, rule',rule,min(choices,key=lambda a:a[:3]),flush=True)
```
