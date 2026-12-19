```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import numpy as np

start = monotonic()

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def pack(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

def local(A,S):
    return sum(((A[i]>>j)&1)<<k for k,(i,j) in enumerate(C(S,2)))

def proj(T,S):
    a = np.zeros(len(T),np.uint8)
    for j,i in enumerate(S):
        a |= (((T>>i)&1)<<j).astype(np.uint8)
    return a

one = defaultdict(set)
two = defaultdict(lambda: defaultdict(set))
for p in permutations(range(6)):
    if p[0] > p[-1]: continue
    a = [0]*6
    for i,j in zip(p,p[1:]):
        a[i] |= 1<<j
        a[j] |= 1<<i
    one[local(a,range(5))].add(a[5]&31)
    two[local(a,range(4))][a[4]>>5,a[4]&15].add(a[5]&15)
one = {h:np.array([j not in d for j in range(32)]) for h,d in one.items()}

def forbid_pairs(A,T,L,sets):
    for S in sets:
        rules = two.get(local(A,S))
        if not rules: continue
        c = proj(T,S)
        groups = [np.flatnonzero(c==j).tolist() for j in range(16)]
        bb = [pack(c==j) for j in range(16)]
        for (e,i),bad in rules.items():
            b = ~sum(bb[j] for j in bad)
            if b != -1:
                for x in groups[i]: L[e][x] &= b

def rep_ok(s,t,u=None,e=0):
    c = (t&63).bit_length()-1
    d = (u&63).bit_length()-1 if u is not None else -1
    if c == d: return True
    p = [0]*6
    for i,j in C(range(6),2):
        if {i,j} == {c,d}: b=e
        elif c in (i,j): b=t>>(6+i+j-c)&1
        elif d in (i,j): b=u>>(6+i+j-d)&1
        else: b=j<s
        if b: p[i]|=1<<j; p[j]|=1<<i
    used=sum(1<<i for i in range(6) if p[i])
    return used.bit_count()<=s and all(not x or x==(used^(1<<i)) for i,x in enumerate(p))

def root(s):
    A=[(63^(1<<i))|(64<<i) for i in range(6)]
    A += [(1<<i)|(((((1<<s)-1)^(1<<i))<<6) if i<s else 0) for i in range(6)]
    T=np.arange(4096,dtype=np.uint32)
    T=T[(T&63)!=0]
    for S in C(range(12),5):
        d=one.get(local(A,S))
        if d is not None: T=T[d[proj(T,S)]]
    T=np.array([t for t in map(int,T) if (t&63).bit_count()!=1 or rep_ok(s,t)],dtype=np.uint32)
    n=len(T); L=[[(1<<n)-1]*n for _ in range(2)]
    forbid_pairs(A,T,L,C(range(12),4))
    priv=[(i,int(t)) for i,t in enumerate(T) if int(t&63).bit_count()==1]
    for (i,t),(j,u) in C(priv,2):
        for e in (0,1):
            if not rep_ok(s,t,u,e):
                L[e][i]&=~(1<<j); L[e][j]&=~(1<<i)
    return A,T,L

def extend(A,T,L,live,t):
    # All one-point and pair obstructions not using the new pin
    # were already tested in the parent.
    k=len(A); n=len(T); i=np.flatnonzero(T==t).item()
    assert live>>i&1
    js=[]; vs=[]
    for e in (0,1):
        for j in bits(live & L[e][i]):
            js.append(j); vs.append(int(T[j])|(e<<k))
    B=[a|(((t>>v)&1)<<k) for v,a in enumerate(A)]+[t]
    V=np.array(vs,dtype=np.uint32)
    ix=np.array(js,dtype=np.intp)
    F=[]
    for level in L:
        cache={}
        for j in set(js):
            raw=np.frombuffer(level[j].to_bytes((n+7)//8,"little"),dtype=np.uint8)
            cache[j]=pack(np.unpackbits(raw,bitorder="little")[ix])
        F.append([cache[j] for j in js])
    forbid_pairs(B,V,F,(S+(k,) for S in C(range(k),3)))
    return B,V,F

def components(A,B):
    while B:
        c=B&-B; front=c
        while front:
            u=0
            for i in bits(front): u|=A[i]
            front=u&B&~c; c|=front
        yield c
        B^=c

def obligations(A,T):
    k=len(A); M=(1<<k)-1
    pure=set(); cond=set()
    for sz in (4,5):
        for S in C(range(k),sz):
            B=sum(1<<i for i in S); D=B
            for i in S: D|=A[i]
            cc=list(components(A,B)); miss=M&~D
            if sz==5:
                if not miss and len(cc)==1: pure.add(pack((T&B)==0))
            else:
                applies=(T&miss)==miss
                for c in cc: applies&=(T&c)!=0
                if applies.any(): cond.add((pack(applies),pack((T&B)==0),0))
    dom=len(pure),len(cond)
    # Minimum order among counterexamples admitting a dominating clique
    # of at most six. Deleting any v outside Q preserves that class.
    # If N(v) is contained in N[w], shadow v at w on the smaller graph.
    # In the only nontrivial final position, guard w while a second cop
    # walks to v; any escape from v enters N[w]. Thus a bad graph must
    # supply a witness in N(v) minus N[w], whether or not vw is an edge.
    for v in range(6,k):
        for j in range(k):
            if v!=j and not A[v]&~(A[j]|1<<j):
                pure.add(pack(((T&(1<<v))!=0)&((T&(1<<j))==0)))
        # pinned v, external would-be shadow w
        cond.add((pack((T&A[v])==A[v]),pack((T&(1<<v))!=0),0))
    for j in range(k):
        # external v, pinned would-be shadow j
        miss=M&~(A[j]|1<<j)
        cond.add((pack((T&miss)==0),pack((T&(1<<j))==0),1))
    return pure,cond,dom

def game(A,T,L,live):
    k=len(A); n=len(T); U=live|(((1<<(k-6))-1)<<n)
    cover=[pack((T&(1<<i))!=0)|(((A[i]|1<<i)>>6)<<n) for i in range(k)]
    adj=[(L[1][i]&live)|(1<<i)|((int(t)>>6)<<n) for i,t in enumerate(T)]+cover[6:]
    P=list(CR(range(k),2)); ids={p:j for j,p in enumerate(P)}
    moves=[sorted({ids[min(x,y),max(x,y)] for x in bits(A[a]|1<<a) for y in bits(A[b]|1<<b)}) for a,b in P]
    rows=[[U&~(cover[g]|cover[a]|cover[b]) for g in range(6)] for a,b in P]; hist=[]
    while True:
        hist.append(sum(x.bit_count() for row in rows for x in row))
        for j,row in enumerate(rows):
            if 0 in row: return (row.index(0),*P[j]),hist,set()
        @lru_cache(None)
        def pre(m):
            v=0
            for i in bits(m):
                v|=adj[i]
                if v&U==U: break
            return v
        common=[]
        for row in rows:
            v=U
            for m in row:
                v&=pre(m)
                if not v: break
            common.append(v)
        pre.cache_clear()
        new=[]
        for row,op in zip(rows,moves):
            v=U
            for j in op:
                v&=common[j]
                if not v: break
            new.append([x&v for x in row])
        if new==rows:
            return None,hist,{m for row in rows for m in row if not m>>n}
        rows=new

def reduce(A,T,L):
    n=len(T); live=(1<<n)-1
    pure,cond,dom=obligations(A,T)
    co=[a|b for a,b in zip(*L)]
    stages=[]
    while True:
        while True:
            old=live
            for w in sorted(pure,key=int.bit_count):
                w&=live
                if not w: return "NO_WITNESS",stages+[live.bit_count()],live,pure
                for i in bits(live&~w):
                    if not co[i]&w: live^=1<<i
            for applies,w,e in cond:
                w&=live
                for i in bits(applies&live):
                    if not L[e][i]&w: live^=1<<i
            if old==live: break
        op,h,ws=game(A,T,L,live)
        stages.append((live.bit_count(),h[0],h[-1]))
        if op is not None: return ("WIN",op),stages,live,pure
        if ws<=pure: return "SURVIVES",stages,live,pure
        pure.update(ws)

def branch(s,T,live,pure):
    def orbit(t):
        return tuple(tuple(sum((t>>i&1)+2*(t>>(6+i)&1)==v for i in block)
                           for v in range(4)) for block in (range(s),range(s,6)))
    by=defaultdict(list)
    for i in bits(live): by[orbit(int(T[i]))].append(i)
    ix={i:min(int(T[j]) for j in js) for js in by.values() for i in js}
    choices=((tuple(sorted({ix[i] for i in bits(m&live)})),(m&live).bit_count()) for m in pure)
    return min(choices,key=lambda p:(len(p[0]),p[1],p[0])) if pure else ((),0)

queue=[]
for s in (0,2,3,4,5,6):
    A,T,L=root(s)
    out,st,live,pure=reduce(A,T,L)
    print("ROOT",s,len(T),out,st,flush=True)
    if out=="SURVIVES":
        bs,raw=branch(s,T,live,pure)
        print("mandatory split",s,"raw",raw,"orbits",bs,flush=True)
        for t in bs: queue.append((len(bs),s,t,A,T,L,live))
print("one-pin tasks",len(queue),flush=True)
stats=Counter()
for _,s,t,A,T,L,live in sorted(queue,key=lambda p:p[:3]):
    if monotonic()-start>267:
        print("stopping before next branch"); break
    B,V,F=extend(A,T,L,live,t)
    out,st,rem,req=reduce(B,V,F)
    stats[s,str(out if isinstance(out,str) else out[0])]+=1
    print("PIN",s,t,"types",len(V),out,st,
          "smallest raw remaining obligation",
          min(((m&rem).bit_count() for m in req),default=None) if out=="SURVIVES" else None,flush=True)
print("branch totals",dict(stats),flush=True)
```
