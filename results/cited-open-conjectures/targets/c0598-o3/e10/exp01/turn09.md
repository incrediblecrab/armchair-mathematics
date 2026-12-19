```python
import itertools as I, time
from functools import lru_cache
from collections import Counter, defaultdict

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def M(xs): return sum(1<<x for x in xs)
def U(xs):
    a=0
    for x in xs: a|=x
    return a
def edge(i,j):
    if i>j: i,j=j,i
    return j*(j-1)//2+i
@lru_cache(None)
def pairs(n): return tuple((i,j) for j in range(n) for i in range(j))
def enc(A,Q):
    return sum(((A[Q[i]]>>Q[j])&1)<<b for b,(i,j) in enumerate(pairs(len(Q))))
def add(A,t):
    n=len(A)
    return tuple(s|(((t>>i)&1)<<n) for i,s in enumerate(A))+(t,)
def comps(A,s):
    while s:
        a=s&-s
        while True:
            b=a|(U(A[i] for i in bits(a))&s)
            if b==a: break
            a=b
        yield a
        s^=a
p6={M(edge(a,b) for a,b in zip(p,p[1:])) for p in I.permutations(range(6))}
assert len(p6)==360
one=defaultdict(set)
two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for e in p6:
    one[e&1023].add(e>>10)
    two[e>>14][e&63][(e>>6)&15].add((e>>10)&15)
@lru_cache(None)
def col(n,j):
    k=1<<j
    return (((1<<(1<<n))-1)//((1<<k)+1))<<k
@lru_cache(12000)
def pat(n,Q,p):
    z=(1<<(1<<n))-1
    for i,x in enumerate(Q): z &= col(n,x) if p>>i&1 else ~col(n,x)
    return z

A0=tuple(63 ^ (1<<v) ^ ((1<<(3-v)) if v in (0,3) else 0) for v in range(6))
for v in range(6): A0=add(A0,1<<v)
autos=[p+tuple(6+x for x in p) for p in I.permutations(range(6)) if {p[0],p[3]}=={0,3}]
assert len(autos)==48
def tr(t,p): return (t&~4095)|M(p[h] for h in bits(t&4095))
def trc(c,p): return None if c is None else tuple(sorted(p[v] if v<12 else v for v in c))

def node(A,F,use_other_cores):
    n=len(A); pins=(1<<n)-1
    V=((1<<(1<<n))-1)&~pat(n,tuple(range(6)),0)
    for Q in I.combinations(range(n),5):
        for p in one.get(enc(A,Q),()): V&=~pat(n,Q,p)
    colorpin=tuple((x,A[x]&63) for x in range(6,n) if (A[x]&63).bit_count()==1)
    T=[t for t in bits(V) if (t&63).bit_count()!=1 or all(
        a==(t&63) or not t>>x&1 for x,a in colorpin)]
    out=(1<<len(T))-1
    inc=[M(j for j,t in enumerate(T) if t>>v&1) for v in range(n)]
    E=[[out]*len(T) for _ in (0,1)]
    single=[M(j for j,t in enumerate(T) if (t&63)==1<<v) for v in range(6)]
    for s in single:
        cut=U(single)^s
        for j in bits(s): E[1][j]&=~cut
    for Q in I.combinations(range(n),4):
        k=enc(A,Q)
        if k not in two[0] and k not in two[1]: continue
        grp=[out]
        for x in Q: grp=[s&~inc[x] for s in grp]+[s&inc[x] for s in grp]
        for e in (0,1):
            for a,bs in two[e].get(k,{}).items():
                block=U(grp[b] for b in bs)
                if block:
                    for j in bits(grp[a]): E[e][j]&=~block

    # In the first audit the only domination obstructions have size five.
    pure=[]; mixed=[]
    for d in range(4,7 if use_other_cores else 6):
        for Q in I.combinations(range(n),d):
            s=M(Q)
            e=sum((A[x]&s).bit_count() for x in Q)//2
            if d==6 and e>=14: continue
            miss=pins&~(s|U(A[x] for x in Q))
            b=out&~U(inc[x] for x in Q)
            parts=tuple(comps(A,s))
            if d>=5 and not miss and len(parts)==1: pure.append((Q,b))
            if d==4 or d==5 and use_other_cores:
                a=out
                for x in bits(miss): a&=inc[x]
                for part in parts: a&=U(inc[x] for x in bits(part))
                if d==5 and e>=9:
                    a=M(j for j in bits(a) if e+(T[j]&s).bit_count()<14)
                if a: mixed.append((a,b))
    live=out
    while True:
        z=live
        for Q,b in pure:
            pool=b&live
            if not pool: return "dominating",Q
            for j in bits(z&~pool):
                if not pool&(E[0][j]|E[1][j]): z&=~(1<<j)
        for a,b in mixed:
            pool=b&live
            for j in bits(z&a):
                if not pool&E[0][j]: z&=~(1<<j)
        if z==live: break
        live=z

    R=[A[v]|(1<<v)|((inc[v]&live)<<n) for v in range(n)]+[
        t|(((E[1][j]|1<<j)&live)<<n) for j,t in enumerate(T)]
    C=list(I.combinations_with_replacement(range(n),3)); idx={c:j for j,c in enumerate(C)}
    step=[tuple(bits(A[x]|1<<x)) for x in range(n)]
    moves=[{idx[tuple(sorted(q))] for q in I.product(*(step[x] for x in c))} for c in C]
    S=[(pins|(live<<n))&~U(R[x] for x in c) for c in C]
    hist=[]
    while True:
        hist.append(sum(s.bit_count() for s in S))
        if not all(S): return "opening",(C[S.index(0)],hist)
        for c,r in F:
            if not S[idx[c]]>>r&1: return "focus",(c,r,hist)
        pre={s:U(R[h] for h in bits(s)) for s in set(S)}
        B=[pre[s] for s in S]; N=[]
        for s,opts in zip(S,moves):
            for j in opts:
                s &= B[j]
                if not s: break
            N.append(s)
        if N==S: break
        S=N

    choices=[]
    def option(kind,ls):
        ls=tuple(ls)
        if all(h>=n for _,h in ls):
            choices.append((len(ls),kind,ls))
    for j,s in enumerate(S):
        if not s&pins: option("opening",((j,h) for h in bits(s)))
    for _,b in pure: option("witness",((-1,n+h) for h in bits(b&live)))
    for c,r in F:
        for j in moves[idx[c]]:
            t=R[r]&S[j]
            if not t&pins: option("reply",((j,h) for h in bits(t)))
    for c in I.combinations(range(6),3):
        d=tuple(sorted(set(range(6))-set(c)))
        if c>=d: continue
        j,k=idx[c],idx[d]
        assert k in moves[j] and j in moves[k]
        # Consecutive safe singleton robber traces would have disjoint
        # colors, hence could neither be the same vertex nor form an edge.
        option("switch",((i,h) for i in (j,k) for h in bits(S[i])
                         if h<6 or ((A[h] if h<n else T[h-n])&63).bit_count()!=1))
    if not choices: return "unresolved",("no required new pin",hist)
    k,kind,ls=min(choices)
    if not k: return "impossible",kind
    ways={(C[j] if j>=0 else None,T[h-n]) for j,h in ls}
    return "branch",(kind,ways,len(T),live.bit_count(),hist)

def run(use_other_cores,seconds):
    start=time.monotonic(); stats=Counter(); residual=[]; sample={}
    def search(A,F,seq):
        if time.monotonic()-start>seconds:
            residual.append((seq,"time")); return
        why,data=node(A,F,use_other_cores)
        if why=="unresolved":
            residual.append((seq,data)); return
        if why!="branch":
            stats[why]+=1
            sample.setdefault(why,(seq,data))
            return
        kind,ways,nt,live,hist=data
        if len(seq)>=4 or len(ways)>90:
            residual.append((seq,kind,len(ways))); return
        # Quotient only by explicit automorphisms preserving all old pins
        # beyond 11 individually and the set of demanded winning states.
        group=[p for p in autos if all(tr(A[x]&((1<<x)-1),p)==A[x]&((1<<x)-1)
                                      for x in range(12,len(A)))
               and {(trc(c,p),p[r] if r<12 else r) for c,r in F}==set(F)]
        assert group
        rem=set(ways); reps=[]
        while rem:
            c,t=min(rem,key=lambda z:(z[0] or (),z[1]))
            orb={(trc(c,p),tr(t,p)) for p in group}
            reps.append((c,t,len(rem&orb)))
            rem-=orb
        stats["branch"]+=1
        if len(seq)<=1:
            print("NODE",seq,"kind",kind,"types/live",nt,live,"rounds",hist,
                  "raw/reps",len(ways),len(reps),"representatives",reps,flush=True)
        for c,t,_ in reps:
            search(add(A,t),F+(((c,len(A)),) if c is not None else ()),seq+((c,t),))
    search(A0,(),())
    print("AUDIT",("gamma_c=6 only" if not use_other_cores else "using eliminated six-core shapes"),
          "nodes",dict(stats),"unresolved",len(residual),"first",residual[:4],
          "terminal examples",sample,"seconds",round(time.monotonic()-start,2),flush=True)
    return not residual

if not run(False,170):
    run(True,80)
```
