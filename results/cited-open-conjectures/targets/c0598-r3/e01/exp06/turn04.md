```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver

# Search entire invariant masks extending each surviving orbit core, not
# just the core itself. Use path cuts valid at EVERY anonymous pool size.
A = [7 << (3*j) for j in range(4)]
T = [sum(1<<j for j in t) for l in range(4) for t in combinations(range(12),l)]
cases = {4:["000000000000"],3:["000000000012"],
         2:["000000000000","000001000000"],
         1:["000000000000","000000000001","000000000011","000000000012",
            "000000001011","000000011011","000011011011","000011011012","000012012012"]}

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def orb(t,s):
    R={t}
    for _ in range(2):
        t=sum(1<<(3*(i//3)+(i%3+(i//3<s))%3) for i in bits(t))
        R.add(t)
    return tuple(sorted(R))

def adj(X):
    return [sum(1<<j for j,w in enumerate(X) if i!=j and not v&w)
            for i,v in enumerate(X)]

def witness(X):
    H=adj(X)
    def dfs(v,U,P):
        opts=U&H[v]
        if len(P)==5:
            if opts: return P+[(opts&-opts).bit_length()-1]
        elif opts:
            rem=U&~H[v]
            for w in bits(opts):
                p=dfs(w,rem,P+[w])
                if p: return p
    F=(1<<len(X))-1
    for v in range(len(X)):
        p=dfs(v,F^(1<<v),[v])
        if p: return p

def rep(t):
    return t | (((1<<(3-t.bit_count()))-1)<<12)

def solve(s,code,budget):
    start=monotonic()
    others=[[i for i in range(4) if i!=j] for j in range(4)]
    B=A+[v for i in range(4)
         for v in orb(sum(1<<(3*j+int(code[3*j+others[j].index(i)]))
                          for j in others[i]),s)]
    OB={orb(t,s) for t in B}
    groups=[g for g in sorted({orb(t,s) for t in T})
            if g in OB or not witness(B+[rep(t) for t in g])]
    E=[t for g in groups for t in g]
    G=[j+1 for j,g in enumerate(groups) for t in g]
    N=len(E); F=(1<<N)-1
    H=[n|1<<i for i,n in enumerate(adj(E))]
    BI=[E.index(t) for t in B]
    CH=[n|1<<i for i,n in enumerate(adj(B))]
    C=list(combinations(range(len(B)),3))
    safe=[sum(1<<i for i,t in enumerate(E)
              if all(t!=B[j] and t&B[j] for j in c)) for c in C]
    # A perfect matching of two teams is exactly a legal simultaneous move.
    def reachable(c,d):
        a,b,e=(CH[i] for i in c)
        x,y,z=(1<<i for i in d)
        return bool((a&x and ((b&y and e&z) or (b&z and e&y))) or
                    (a&y and ((b&x and e&z) or (b&z and e&x))) or
                    (a&z and ((b&x and e&y) or (b&y and e&x))))
    D=[[j for j,d in enumerate(C) if reachable(c,d)] for c in C]
    for ds in D: ds.sort(key=lambda j:safe[j].bit_count())
    roots=[C.index(c) for c in combinations(range(4),3)]
    nr=len(groups)
    livevars={}; byrow=defaultdict(list)
    cnt=Counter()
    with Solver(name='g4') as S:
        for i in BI: S.add_clause([G[i]])
        def lv(c,r):
            nonlocal nr
            key=c,r
            if key not in livevars:
                nr+=1
                livevars[key]=nr
                byrow[c].append((r,nr))
                S.add_clause([-nr,G[r]])
            return livevars[key]
        for c in range(len(C)):
            S.add_clause(sorted({G[r] for r in bits(safe[c])}))
        for c in roots: S.add_clause([lv(c,r) for r in bits(safe[c])])
        S.set_phases(list(range(-nr,0)))
        while monotonic()-start<budget:
            if not S.solve(): return "UNSAT",dict(cnt)
            cnt["models"]+=1
            model={v for v in S.get_model() if v>0}
            I=[i for i,g in enumerate(G) if g in model]
            M=sum(1<<i for i in I)
            # Find multiple path clauses by removing an optional orbit
            # after each witness. Common anonymous completions suffice for
            # these cuts; no edge relies on two fresh anonymous names.
            J=I[:]; cuts=0
            while True:
                p=witness([rep(E[i]) for i in J])
                if not p: break
                gs=sorted({G[J[j]] for j in p if E[J[j]] not in B})
                assert gs
                S.add_clause([-g for g in gs]); cuts+=1
                J=[i for i in J if G[i]!=gs[-1]]
            if cuts:
                cnt["path_cuts"]+=cuts
                continue
            L=[0]*len(C)
            for c,row in byrow.items():
                L[c]=sum(1<<r for r,v in row if v in model)
            cover=[0]*len(C)
            for c,m in enumerate(L):
                for r in bits(m): cover[c]|=H[r]
            for c,m in enumerate(L):
                if not m: continue
                pending=m
                # Prioritize transitions with no reply even if every
                # currently retained safe trace were marked live.
                for strict in (True,False):
                    for d in D[c]:
                        bad=pending & ~cover[d]
                        while bad:
                            z=bad&-bad; bad^=z; r=z.bit_length()-1
                            replies=safe[d]&H[r]
                            if strict and replies&M: continue
                            S.add_clause([-lv(c,r)]+[lv(d,u) for u in bits(replies)])
                            cuts+=1; pending^=z
                        if not pending: break
                    if not pending: break
                if cuts>=120: break
            if not cuts:
                return "survives restricted game",([E[i] for i in I],dict(cnt))
            cnt["transition_cuts"]+=cuts
        return "budget",dict(cnt)

for s in (4,3,2,1):
    for c in cases[s]:
        status,detail=solve(s,c,14)
        print(s,c,status,detail,flush=True)
```
