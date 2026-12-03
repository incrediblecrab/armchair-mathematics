```python
import itertools as I
import time
from functools import lru_cache
from collections import defaultdict, Counter
import numpy as np
from pysat.solvers import Solver

# A type in the pool means an actual vertex outside the seed. In addition
# to testing moves inside the seed, let any of the four cops step onto an
# existing type. A safe reply must admit a NONEDGE to every such cop.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def code(g,vs):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(I.combinations(vs,2)))

one,two=defaultdict(set),defaultdict(set)
for p in I.permutations(range(7)):
    if p[0]>p[-1]: continue
    g=[0]*7
    for v,w in zip(p,p[1:]):
        g[v]|=1<<w
        g[w]|=1<<v
    one[code(g,range(6))].add(g[6])
    two[code(g,range(5))].add((g[5]&31,g[6]&31,(g[5]>>6)&1))

def cols(ms):
    a=np.asarray(ms,dtype=np.uint32)
    return [int.from_bytes(np.packbits((a&(1<<i))!=0,bitorder="little").tobytes(),"little")
            for i in range(10)]

def parts(col,vs,full):
    z=[full]
    for v in vs: z=[x&~col[v] for x in z]+[x&col[v] for x in z]
    return z

def run(mask,seconds):
    start=time.monotonic()
    g=[0]*10
    def edge(a,b):
        g[a]|=1<<b
        g[b]|=1<<a
    for i in range(5):edge(i,i+1)
    for i in range(4):edge(i,i+6);edge(5,i+6)
    for i,(a,b) in enumerate(I.combinations(range(6,10),2)):
        if mask>>i&1:edge(a,b)
    N=[a|(1<<i) for i,a in enumerate(g)]
    c0=(0,1,2,3)
    req=[(c0,5)]+[(tuple(v for v in c0 if v!=i)+(4,),6+i) for i in c0]
    col=cols(range(1024))
    live=(1<<1024)-1
    for vs in I.combinations(range(10),6):
        bad=one.get(code(g,vs))
        if bad:
            P=parts(col,vs,live)
            for x in bad:live&=~P[x]
    M=list(bits(live))
    nt=len(M);full=(1<<nt)-1
    col=cols(M)
    E=[[full]*nt for _ in range(2)]
    for vs in I.combinations(range(10),5):
        bad=two.get(code(g,vs))
        if not bad:continue
        P=parts(col,vs,full)
        kill=defaultdict(int)
        for t,u,e in bad:
            if P[t]:kill[t,e]|=P[u]
        for (t,e),z in kill.items():
            for j in bits(P[t]):E[e][j]&=~z
    Q=list(I.combinations_with_replacement(range(10),4))
    ids={c:j for j,c in enumerate(Q)}
    dest=[sorted({ids[tuple(sorted(d))] for d in I.product(*(bits(N[i]) for i in c))}) for c in Q]
    safe=[full&~(col[a]|col[b]|col[c]|col[d]) for a,b,c,d in Q]
    oldtype=[M.index(a) for a in N]
    S=safe.copy()
    while True:
        @lru_cache(None)
        def pred(s):
            z=0
            for t in bits(s):z|=E[1][t]
            return z
        post=[pred(x) for x in S]
        nxt=[]
        for j,s in enumerate(S):
            for d in dest[j]:
                s&=post[d]
                if not s:break
            nxt.append(s)
        if S==nxt:break
        S=nxt
    if any(not(S[ids[c]]>>oldtype[r]&1) for c,r in req):
        print(mask,'CLOSED at projected root',flush=True)
        return
    compat=[full&~(x|y) for x,y in zip(*E)]
    conf=[[-t-1,-u-1] for t,v in enumerate(compat) for u in bits(v) if t<u]
    st=Counter()
    with Solver(name='g4',bootstrap_with=conf) as sat:
        for i in set(oldtype):sat.add_clause([i+1])
        states=[]
        varmap={}
        def wvar(j,t):
            k=j*nt+t
            if k not in varmap:
                v=nt+1+len(varmap);varmap[k]=v
                states.append((j,t,v))
                sat.add_clause([-v,t+1])
            return varmap[k]
        obligations={(d,r) for c,r in req for d in dest[ids[c]]}
        for d,r in sorted(obligations):
            sat.add_clause([wvar(d,t) for t in bits(S[d]&col[r])])
        # Return necessary pool clauses against mixed (old/new) cop moves.
        # Positive reply types may be overoptimistic, never too restrictive.
        oldok=[full^x for x in col]
        def mixed(c,initial,guard,pool,limit):
            slot=[]
            for v in c:
                cand=[(oldok[i],i) for i in bits(N[v])]
                cand.extend((E[0][i],10+i) for i in bits(col[v]&pool))
                projected={}
                for ok,i in cand:
                    u=initial&pool&ok
                    if u not in projected:projected[u]=(ok,i)
                lean=[]
                for u,(ok,i) in sorted(projected.items(),key=lambda kv:(kv[0].bit_count(),kv[1][1])):
                    if all(w&~u for w,_,_ in lean):lean.append((u,ok,i))
                slot.append(lean)
            slot.sort(key=len)
            # If even the intersection of all possible remaining responses
            # contains a present type, no combination of moves can cut it.
            tail=[0]*5
            for k in range(3,-1,-1):
                u=initial&pool
                for w,_,_ in slot[k]:u&=w
                tail[k]=u|tail[k+1]
            added=0
            def walk(k,rem,glob,neg):
                nonlocal added
                if rem&tail[k]:return
                if k==4:
                    if rem or not neg:return
                    sat.add_clause(([-guard] if guard else [])+
                                   [-1-i for i in sorted(set(neg))]+
                                   [1+i for i in bits(glob)])
                    added+=1
                    return
                for w,ok,i in slot[k]:
                    walk(k+1,rem&w,glob&ok,neg if i<10 else neg+(i-10,))
                    if added>=limit:return
            walk(0,initial&pool,initial,())
            return added
        phase=0
        while time.monotonic()-start<seconds:
            if not sat.solve():
                print(mask,'CLOSED: mixed-move necessary clauses UNSAT',dict(st),
                      'vars',len(states),'seconds',round(time.monotonic()-start,2),flush=True)
                return
            st['models']+=1
            yes={i for i in sat.get_model() if i>0}
            pool=sum(1<<i for i in range(nt) if i+1 in yes)
            act=defaultdict(int)
            chosen=[(j,t,v) for j,t,v in states if v in yes]
            for j,t,v in chosen:act[j]|=1<<t
            cuts=0
            for c,r in req:cuts+=mixed(c,col[r],0,pool,8)
            st['mixed-root']+=cuts
            for j,t,v in chosen:
                bad=[d for d in dest[j] if not E[1][t]&act[d]]
                if not bad:continue
                d=min(bad,key=lambda d:(E[1][t]&S[d]).bit_count())
                sat.add_clause([-v]+[wvar(d,u) for u in bits(E[1][t]&S[d])])
                cuts+=1;st['old-move']+=1
            if cuts:continue
            # For a winning type t, the outgoing robber edge to u is also
            # mandatory. Representatives of all chosen cop types exist.
            # Even a pass is representable by a fresh adjacent true twin.
            ordered=sorted(chosen,key=lambda jtv:(pool&E[1][jtv[1]]).bit_count())
            checked=0
            for j,t,v in ordered:
                cuts+=mixed(Q[j],E[1][t],v,pool,2)
                checked+=1
                if cuts>=120 or time.monotonic()-start>=seconds:break
            st['mixed-followup']+=cuts
            phase+=1
            if not cuts and checked==len(chosen):
                print(mask,'UNRESOLVED: mixed-move relaxation SAT','pool',pool.bit_count(),
                      'winning state variables true',len(chosen),dict(st),flush=True)
                return
        print(mask,'UNRESOLVED: budget',dict(st),'followup phases',phase,
              'pool',pool.bit_count(),'vars',len(states),flush=True)

for m in (31,55,62,63):
    run(m,61)
```
