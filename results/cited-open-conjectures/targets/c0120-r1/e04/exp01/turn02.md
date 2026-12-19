```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from heapq import heappush, heappop
import time

clock = time.monotonic
start = clock()

def edge(a,b):
    return (a,b) if a<b else (b,a)

def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b

@lru_cache(None)
def triang(a,b):
    if b-a<=1: return ((),)
    return tuple(tuple(sorted(L+R+(((a,k),) if k>a+1 else ())+
                              (((k,b),) if b>k+1 else ())))
                 for k in range(a+1,b) for L in triang(a,k) for R in triang(k,b))

def transform(N,s,k,e):
    return edge((s*e[0]+k)%N,(s*e[1]+k)%N)

def symmetries(N,T):
    return [(s,k) for s in (1,-1) for k in range(N)
            if set(transform(N,s,k,e) for e in T)==set(T)]

def reps(N):
    return [T for T in sorted(triang(0,N-1))
            if all(T<=tuple(sorted(transform(N,s,k,e) for e in T))
                   for s in (1,-1) for k in range(N))]

def mul(F,G):
    out=Counter()
    for v,h in F.items():
        for w,k in G.items():
            out[tuple(x+y for x,y in zip(v,w))]+=h*k
    return out

def ptolemy(N,T):
    D=len(T); zero=(0,)*D
    @lru_cache(None)
    def P(e):
        a,b=e
        if b-a in (1,N-1): return {zero:1}
        if e in T: return {tuple(int(d==e) for d in T):1}
        f=next(d for d in T if cross(d,e))
        c,d=f; i=T.index(f)
        F=mul(P(edge(a,c)),P(edge(b,d)))
        F.update(mul(P(edge(a,d)),P(edge(b,c))))
        return {v[:i]+(v[i]-1,)+v[i+1:]:h for v,h in F.items()}
    for a,b,c,d in combinations(range(N),4):
        F=mul(P((a,b)),P((c,d)))
        F.update(mul(P((a,d)),P((b,c))))
        assert F==mul(P((a,c)),P((b,d)))
    return P

class Limit(Exception): pass

def solve(N,T,S,P,j,cap,deadline):
    # Simultaneous project-and-lift for a downward-closed collection of
    # allowed color sets. Restricting to any one allowed set gives the
    # usual full toric GB computation: reductions preserve color degrees,
    # and every critical pair in that restriction is processed.
    D=len(T); Fs=[P(e) for e in S]
    terms=[]; groups=[]; duplicate=[]
    for i,F in enumerate(Fs):
        seen={}; ids=[]
        for v in sorted(F):
            off=v[:j]+v[j+1:]
            if off in seen:
                duplicate.append((((i,v),),((i,terms[seen[off]][1]),)))
            else:
                seen[off]=len(terms); ids.append(len(terms)); terms.append((i,v))
        groups.append(ids)
    m=len(terms); bits=10; mask=(1<<bits)-1
    U=[1<<(bits*k) for k in range(m+1)]
    ones=sum(U); H=ones<<(bits-1)
    color=[1<<i for i,v in terms]+[0]
    bad=[sum(1<<h for h,f in enumerate(S) if cross(e,f)) for e in S]
    def check():
        if clock()>deadline: raise Limit("time")
    def lanes(z):
        used=(H+z-ones)&H
        while used:
            u=used&-used; used-=u
            yield (u.bit_length()-1)//bits
    def gcd(a,b):
        sel=(((H+a-b)&H)>>(bits-1))*mask
        return (b&sel)|(a&~sel)
    def gb(inputs,weight=None):
        G=[]; Q=[]; buckets=defaultdict(list); byvar=defaultdict(list)
        meta=[]
        def divisor(z):
            for k in lanes(z):
                for a,b in buckets[k]:
                    if (H+z-a)&H==H: return a,b
        def nf(z):
            count=0
            while True:
                rule=divisor(z)
                if rule is None: return z
                z=z-rule[0]+rule[1]
                if z&H: raise Limit("packed exponent")
                count+=1
                if count%512==0: check()
        def add(a,b):
            if a==b: return
            if (a|b)&H: raise Limit("packed exponent")
            g=gcd(a,b); a,b=nf(a-g),nf(b-g)
            if a==b: return
            g=gcd(a,b); a-=g; b-=g
            dw=weight(a)-weight(b) if weight else 0
            if dw<0 or (dw==0 and a<b): a,b=b,a
            variables=list(lanes(a))
            colors=0; blocked=0
            for k in variables:
                colors|=color[k]
                if k<m: blocked|=bad[terms[k][0]]
            assert not (colors&blocked) and colors.bit_count()<=cap
            idx=len(G)
            if idx>32000 or len(Q)>350000: raise Limit("size")
            others=set()
            for k in variables: others.update(byvar[k])
            for i in others:
                old=meta[i]
                if blocked&old or (colors|old).bit_count()>cap: continue
                c,d=G[i]; g=gcd(a,c)
                heappush(Q,((a+c-g)%mask,idx,i,g))
            for k in variables: byvar[k].append(idx)
            buckets[variables[-1]].append((a,b)); G.append((a,b)); meta.append(colors)
        for i,(a,b) in enumerate(inputs):
            if i%32==0: check()
            add(a,b)
        cnt=0
        while Q:
            _,i,k,g=heappop(Q); a,b=G[i]; c,d=G[k]
            add(b+c-g,d+a-g); cnt+=1
            if cnt%64==0: check()
        small=[]; buckets.clear()
        for a,b in sorted(G):
            if divisor(a) is None:
                small.append((a,b)); buckets[(a.bit_length()-1)//bits].append((a,b))
        return [(a,nf(b)) for a,b in small]

    G=[(U[k],U[ids[0]]) for ids in groups for k in ids[1:]]
    rows=[]
    for r in range(D):
        if r==j: continue
        w=[v[r] for _,v in terms]
        for ids in groups:
            lo=min(w[k] for k in ids)
            for k in ids: w[k]-=lo
        if any(w): rows.append(w)
    for w in sorted(rows,key=lambda w:(sum(w),w)):
        @lru_cache(65536)
        def wt(a): return sum(((a>>(bits*k))&mask)*w[k] for k in lanes(a))
        G1=gb(G,wt); lifted=[]
        for a,b in G1:
            h=wt(a)-wt(b); assert h>=0
            if h>=1<<(bits-1): raise Limit("slack")
            lifted.append((a,b+h*U[m]))
        wt.cache_clear()
        G=[(a,b) for a,b in gb(lifted) if (a|b)<U[m]]
        if not G: break
    def unpack(a):
        return tuple(terms[k] for k in lanes(a) for _ in range((a>>(bits*k))&mask))
    moves=duplicate+[(unpack(a),unpack(b)) for a,b in G]
    hist=Counter(); long={}; example=None
    def info(A):
        p=tuple(sorted(i for i,v in A))
        v=tuple(map(sum,zip(*(v for i,v in A))))
        return p,v[:j]+v[j+1:],v[j]
    for A,B in sorted(moves,key=lambda g:len(g[0])):
        p,off,q=info(A); p2,off2,r=info(B)
        assert p==p2 and off==off2
        jump=abs(q-r); hist[len(A),jump]+=1
        if jump<2: continue
        if (p,off) not in long:
            axes=[k for k in range(D) if k!=j]
            todo=sorted((Fs[i] for i in p),key=len)
            lo=[sum(min(v[i] for v in F) for F in todo) for i in axes]
            hi=[sum(max(v[i] for v in F) for F in todo) for i in axes]
            C={(0,)*D:1}
            for F in todo:
                check()
                lo=[h-min(v[i] for v in F) for h,i in zip(lo,axes)]
                hi=[h-max(v[i] for v in F) for h,i in zip(hi,axes)]
                C={v:h for v,h in mul(C,F).items()
                   if all(l<=b-v[i]<=u for i,b,l,u in zip(axes,off,lo,hi))}
            row=sorted((v[j],h) for v,h in C.items())
            assert q in dict(row) and r in dict(row)
            cert=(N,T,T[j],tuple(sorted(Counter(S[i] for i in p).items())),off,row)
            if len(row)!=row[-1][0]-row[0][0]+1:
                print("GAP",cert,"move",A,B,flush=True)
                raise SystemExit
            long[p,off]=row
            if example is None or jump>example[0]: example=jump,cert
    return hist,len(long),example

def runseed(N,T,S,cap,end,perdir):
    P=ptolemy(N,T); S=tuple(sorted(S)); cap=min(cap,len(T))
    sy=[(s,k) for s,k in symmetries(N,T)
        if set(transform(N,s,k,e) for e in S)==set(S)]
    js=[j for j in range(len(T))
        if T[j]==min(transform(N,s,k,T[j]) for s,k in sy)]
    H=Counter(); done=[]; misses=[]; nf=0; example=None
    for j in js:
        if clock()>end: break
        try: h,f,ex=solve(N,T,S,P,j,cap,min(end,clock()+perdir))
        except Limit as e:
            misses.append((T[j],str(e))); continue
        H.update(h); nf+=f
        done.extend({transform(N,s,k,T[j]) for s,k in sy})
        if ex and (example is None or ex[0]>example[0]): example=ex
    print("A"+str(N-3),"T",T,"colors",len(S),"cap",cap,
          "directions",sorted(done),"unfinished",sorted(set(T)-set(done)),
          "GB moves",sum(H.values()),"max degree",max((d for d,g in H),default=0),
          "jump histogram",sorted((g,sum(h for (d,x),h in H.items() if x==g))
                                  for g in set(g for d,g in H)),
          "long fibers",nf,"example",example,"limits",misses,
          "t",round(clock()-start,1),flush=True)
    return set(done)==set(T)

def allcolors(N,T):
    return [e for e in combinations(range(N),2) if e[1]-e[0] not in (1,N-1) and e not in T]

# First exhaust all target triangulations simultaneously for A4 and A5.
for N,end in [(7,start+14),(8,start+100)]:
    Ts=reps(N); completed=0
    for T in Ts:
        if clock()>end: break
        completed+=runseed(N,T,allcolors(N,T),N-3,end,5)
    print("rank",N-3,"all directions/all targets for",completed,"of",len(Ts),
          "initial orbits; labeled triangulations",len(triang(0,N-1)),flush=True)

# For each central triangle, include EVERY diagonal joining interiors of
# different arms, not just one product. The compatibility cutoff includes
# all powers on every allowed triple and quadruple.
for N,T,(a,b,c),cut in [
 (9,((0,3),(3,6),(0,6),(0,2),(3,5),(6,8)),(0,3,6),45),
 (10,((0,3),(3,6),(0,6),(0,2),(3,5),(6,8),(6,9)),(0,3,6),55),
 (11,((0,4),(4,7),(0,7),(0,2),(0,3),(4,6),(7,9),(7,10)),(0,4,7),60)]:
    arms=[range(a+1,b),range(b+1,c),range(c+1,N)]
    S=sorted(edge(x,y) for u,v in combinations(arms,2) for x in u for y in v)
    families=[tuple(F) for F in combinations(S,4)
              if not any(cross(e,f) for e,f in combinations(F,2))]
    print("arms",N,S,"compatible quadruples",len(families),flush=True)
    end=min(start+287,clock()+cut)
    runseed(N,T,S,4,end,cut/len(T)+1)
print("seconds",round(clock()-start,2))
```
