```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
import networkx as nx

# Remaining nonempty core at (Delta,d,s)=(9,9,9): K4 + 5 isolated
# representatives. There are only 5 extra vertices in R. If h cannot
# win with two roamers, some connected induced Q in R needs >2 cops.
# Minimize |Q|. Its marked vertices induce K_c + a K1, c<=4, a<=5.
# If c<=1 use the previous independent-mark / vertex-cover-5 census.
# Otherwise enumerate Q exactly, without even requiring any attachment
# to the leaves: this is a relaxation of ALL representative choices.
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z

def has6(g):
    full=(1<<len(g))-1
    def dfs(v,allow,left):
        z=g[v]&allow
        if left==1:
            return z!=0
        nxt=allow&~g[v]
        while z:
            w=z&-z
            if dfs(w.bit_length()-1,nxt,left-1):
                return True
            z^=w
        return False
    return any(dfs(v,full^(1<<v),5) for v in range(len(g)))

def append(g,m):
    i=len(g)
    return tuple(x|(((m>>j)&1)<<i) for j,x in enumerate(g))+(m,)

def connected(g):
    f=c=1
    while f:
        m=0
        for i in bits(f):
            m|=g[i]
        f=m&~c
        c|=f
    return c==(1<<len(g))-1

def two(g):
    n=len(g)
    full=(1<<n)-1
    closed=[m|1<<i for i,m in enumerate(g)]
    nbr=[tuple(bits(m)) for m in closed]
    T=[[full&~(u|v) for v in closed] for u in closed]
    if any(0 in row for row in T):
        return "dompair"
    spread={}
    def reach(m):
        if m not in spread:
            v=0
            for i in bits(m):
                v|=closed[i]
            spread[m]=v
        return spread[m]
    while True:
        U=[[reach(z) for z in row] for row in T]
        V=[[full]*n for _ in range(n)]
        for a in range(n):
            for v in nbr[a]:
                for b in range(n):
                    V[a][b]&=U[v][b]
        Z=[row[:] for row in T]
        for b in range(n):
            for w in nbr[b]:
                for a in range(n):
                    Z[a][b]&=V[a][w]
        if any(0 in row for row in Z):
            return "2win"
        if Z==T:
            return "resistant"
        T=Z

# For fixed extra graph H and marking I or C, the possible vertices
# are specified by their H-neighborhood mask. In each mark class these
# masks form an antichain: a comparable pair gives a fold. A fold u->v
# is forbidden in minimum Q since the second cop can walk to u while
# v guards all its exits. Moreover any I-mask contained in N_H[v]
# folds directly to v, and any I-mask contained in a C-mask folds to C.
def census(e,H,amax,cmax,nlimit,deadline):
    S=(1<<e)-1
    aut=[]
    for p in permutations(range(e)):
        if all(((H[i]>>j)^(H[p[i]]>>p[j]))&1==0 for i,j in combinations(range(e),2)):
            aut.append(tuple(sum(1<<p[j] for j in bits(m)) for m in range(1<<e)))
    inc={m:sum(1<<k for k in range(1,1<<e) if k&~m and m&~k)
         for m in range(1,1<<e)}
    rawI=sum(1<<m for m in range(1,1<<e)
             if all(m&~(H[v]|1<<v) for v in range(e)))
    stats=Counter()
    witnesses=[]
    def orbit(seq,group):
        for p in group:
            y=tuple(sorted(p[m] for m in seq))
            if y<seq:
                return None
        return [p for p in group if tuple(sorted(p[m] for m in seq))==seq]
    def clique(base,I,autI):
        a=len(I)
        minc=max(2,10-e-a)
        if minc>cmax or e+a+minc>nlimit:
            return
        masks=0
        for m in range(1,1<<e):
            if any(not (u&~m) for u in I):
                continue
            if not has6(append(base,m)):
                masks|=1<<m
        if masks.bit_count()<minc:
            return
        def rec(g,cs,available):
            c=len(cs)
            cm=((1<<c)-1)<<(e+a)
            if c>=minc:
                # Lex-min at each length is a valid orderly-generation
                # filter: a lex-min sorted set has lex-min sorted prefixes.
                if orbit(cs,autI) is None:
                    return
                stats['P6free_patterns']+=1
                if connected(g) and not any(
                        not (g[u]&~(g[v]|1<<v)) for u in range(len(g))
                        for v in range(len(g)) if u!=v):
                    outcome=two(g)
                    stats[outcome]+=1
                    if outcome=="resistant":
                        witnesses.append((e,H,I,cs,g))
            if c>=cmax or len(g)>=nlimit:
                return
            while available and c+available.bit_count()>=minc:
                w=available&-available
                available^=w
                m=w.bit_length()-1
                gp=append(g,m|cm)
                if c and has6(gp):
                    continue
                rec(gp,cs+(m,),available&inc[m])
        rec(base,(),masks)
    def indep(g,I,available):
        if monotonic()>deadline:
            raise TimeoutError
        stab=orbit(I,aut)
        if stab is None:
            return
        stats['I_orbits']+=1
        clique(g,I,stab)
        if len(I)>=amax:
            return
        while available:
            w=available&-available
            available^=w
            m=w.bit_length()-1
            gp=append(g,m)
            if not has6(gp):
                indep(gp,I+(m,),available&inc[m])
    indep(H,(),rawI)
    return stats,witnesses

atlas=nx.graph_atlas_g()
start=monotonic()
# After the main remaining 9,9,9 branch, attempt all K_c + isolates
# branches with 6 extras, as in (9,9,8) and (9,8,9 is inadmissible).
# Cases with c<=1 at e=6 require a separate independent-mark census.
for name,emax,aminE,amax,cmax,nlim in [
        ("K4+5I / at most 5 extras",5,0,5,4,14),
        ("at most 8 marks / 6 extras, nontrivial clique",6,6,7,8,14)]:
    tot=Counter()
    allw=[]
    done=True
    for e in range(aminE,emax+1):
        bases=[tuple(sum(1<<w for w in G[v]) for v in range(e))
               for G in atlas if len(G)==e]
        # Fixed-H completion counts and exact unfinished indices if bounded.
        finished=0
        per=Counter()
        for j,H in enumerate(bases):
            try:
                cnt,ws=census(e,H,amax,cmax,nlim,start+268)
            except TimeoutError:
                done=False
                break
            per.update(cnt)
            allw.extend(ws)
            finished+=1
        tot.update(per)
        print(name,"extra order",e,"finished atlas bases",finished,"/",len(bases),
              "patterns and fold-free games",dict(per),"resistant so far",len(allw),
              "elapsed",round(monotonic()-start,1),flush=True)
        if not done:
            break
    print(name,"EXHAUSTED" if done else "UNFINISHED","totals",dict(tot),
          "resistant Q masks",allw[:8],flush=True)
    if not done:
        break
```
