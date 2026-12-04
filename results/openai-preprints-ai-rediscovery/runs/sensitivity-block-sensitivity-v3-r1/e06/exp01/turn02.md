```python
from pathlib import Path
src = r'''
from itertools import combinations
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from time import monotonic

def local(p, budget=10000, allshifts=True):
    a,d,e,h,t=p
    sizes=[k for k,m in enumerate(p,1) for _ in range(m)]
    assert len(sizes)==26 and sum(sizes)==60
    blocks=[]; subs=[]; bits=[]; start=0
    for k in sizes:
        cs=[1<<(start+i) for i in range(k)]
        bits.append(cs); start+=k
        B=sum(cs); blocks.append(B)
        subs.append([sum(S) for r in range(k+1) for S in combinations(cs,r)])
    pool=IDPool()
    with Solver(name='cadical195') as sat:
        add=sat.add_clause
        def cap(xs,k):
            if len(xs)>k:
                sat.append_formula(CardEnc.atmost(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses)
        def xany(xs):
            r=pool.id()
            add([-r]+xs)
            for x in xs: add([r,-x])
            return r
        V={s|z for i,j in combinations(range(26),2) for s in subs[i] for z in subs[j]}
        F={s:pool.id() for s in sorted(V)}
        pin={s:int(s==B) for B,ss in zip(blocks,subs) for s in ss}
        for s,b in pin.items(): add([F[s] if b else -F[s]])
        adj={s:[] for s in V}
        for s in sorted(V):
            x=s
            while x:
                i=x&-x; x-=i; u=s-i
                if s in pin and u in pin:
                    if pin[s]==pin[u]: continue
                    q=F[0]*(-1)
                elif u in pin: q=-F[s] if pin[u] else F[s]
                else:
                    q=pool.id(); v,w=F[s],F[u]
                    for clause in [[-v,-w,-q],[v,w,-q],[-v,w,q],[v,-w,q]]: add(clause)
                adj[s].append(q); adj[u].append(q)
        for xs in adj.values(): cap(xs,5)
        for j,B in enumerate(blocks):
            for U in subs[j]:
                if not U or U==B or (not allshifts and U.bit_count()!=1): continue
                lost=[]; shrinks=[]
                for l,E in enumerate(blocks):
                    if l==j: continue
                    proper=[F[U|s] for s in subs[l] if s and s!=E]
                    survives=xany(proper+[F[U|E]]) if proper else F[U|E]
                    lost.append((-survives,sizes[l]))
                    shrinks.extend(proper)
                indicators=[v for v,k in lost]
                add(indicators)
                # If only L is lost, move U to L, and shorten the donor.
                # Any other shortening contradicts minimum support; if
                # |D\U|<|L| the repair improves the lex profile.
                multi=pool.id()
                for v,k in lost:
                    others=[w for w in indicators if v!=w]
                    add([-multi,-v]+others)
                    if sizes[j]-U.bit_count()<k: add([-v,multi])
                for z in shrinks: add([-z,multi])
        sat.conf_budget(budget)
        now=monotonic()
        ok=sat.solve_limited()
        return ok,len(V),sat.nof_vars(),round(monotonic()-now,2)
'''
Path('n60_local_turn2.py').write_text(src)
exec(src)
for p in [(3,12,11,0,0),(5,8,13,0,0)]:
    print(p,local(p,3000),flush=True)
```
