```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, factorial, prod
from time import monotonic

# Condition on the columns A of the SMALLEST equal marks. In particular,
# for H=(h,...,h,g) the remaining operator, after removing prod_i w_i,
# is sum_l (d_l+z_l) E_l - sum_l z_l at n=J+1_A, where
# w_i=j_i-h, d_i=(j_i-g)_+, z_i=1_A(i)d_i/w_i.
# At a tie, the right resolution dominates the left since d_R>=d_L+z_L.
# At strict n, the maximal-column shift alone pays sum z_i: each nonzero
# z_i<1 and there are at most d_max distinct integers strictly above g.
# This covers arbitrary rank and any multiplicity of the smallest mark
# when the largest mark is single and the terminal factor is Delta.
# Test whether the SAME conditioning works for the remaining histories.

def experiment(J, levels, patterns, stats, first):
    r=len(J)
    pairs=[(i,l,J[l]-J[i]) for l in range(r) for i in range(l)]
    zero=(0,)*r
    @cache
    def V(k):
        a,b=1,0
        for i,l,g in pairs:
            c=g+k[l]-k[i]
            a,b=c*a,c*b+g*a
        return a,b  # Delta and its directional derivative in direction J
    @cache
    def pre(H):
        states={zero:1}
        for g in sorted(set(H),reverse=True):
            nxt=defaultdict(int)
            for B in combinations([i for i,j in enumerate(J) if j>g],H.count(g)):
                for k,v in states.items():
                    def go(t,n,w):
                        if t==len(B):
                            nxt[n]+=w
                            return
                        i=B[t]
                        go(t+1,n[:i]+(n[i]+1,)+n[i+1:],w*(J[i]-g+n[i]))
                        if n[i]:
                            go(t+1,n,-w*n[i])
                    go(0,k,v)
            states={k:v for k,v in nxt.items() if v}
        return tuple(states.items())

    for pat in patterns:
        s=sum(pat)
        for hs in combinations(levels,len(pat)):
            if any(sum(j>h for j in J)<m for h,m in zip(hs,pat)):
                continue
            h=hs[0]
            tail=tuple(g for g,m in zip(hs[1:],pat[1:]) for _ in range(m))
            H=(h,)*pat[0]+tail
            states=pre(tail)
            total=0
            for A in combinations([i for i,j in enumerate(J) if j>h],pat[0]):
                v=0
                for k,c in states:
                    def finish(t,n,w):
                        if t==len(A):
                            return w*V(n)[4-s]
                        i=A[t]
                        out=finish(t+1,n[:i]+(n[i]+1,)+n[i+1:],w*(J[i]-h+n[i]))
                        if n[i]:
                            out+=finish(t+1,n,-w*n[i])
                        return out
                    v+=finish(0,k,c)
                total+=v
                n=tuple(j+(i in A) for i,j in enumerate(J))
                ties=sum(a==b for a,b in zip(n,n[1:]))
                key=(pat,ties)
                stats["conditioned",*key,(v>0)-(v<0)]+=1
                if s==4 and len(pat)==2 and pat[-1]==1:
                    assert v>=0,(J,H,A,v)
                if v<0 and key not in first:
                    first[key]=(J,H,A,v,None)
            stats["full",pat,0,(total>0)-(total<0)]+=1
            if total<0:
                first.setdefault((pat,"full"),(J,H,(),total,total))
            for key,entry in list(first.items()):
                if entry[:2]==(J,H) and entry[-1] is None:
                    first[key]=entry[:-1]+(total,)

def direct81(J):
    r=len(J); N=r-1+max(J); S=sum(J)+comb(r,2)
    X=1<<(2+(factorial(r)*(N+1)**S).bit_length())
    ps=[[1,0,0,0,0]]
    for n in range(1,N+1):
        p=[X,0,0,0,0]
        for h in range(1,n):
            p=[(X+h)*p[d]+((n-h)*p[d-1] if d else 0) for d in range(5)]
        ps.append(p)
    dp={0:[1,0,0,0,0]}
    for i in range(r):
        nxt={}
        for mask,p in dp.items():
            for l,j in enumerate(J):
                if mask>>l&1: continue
                q=ps[i+j]; sg=1-2*((mask>>(l+1)).bit_count()%2)
                v=nxt.setdefault(mask|(1<<l),[0]*5)
                for d in range(5):
                    v[d]+=sg*sum(p[e]*q[d-e] for e in range(d+1))
        dp=nxt
    v=dp[(1<<r)-1][4]; ans=[]
    for t in range(S+1):
        c=(v+X//2)%X-X//2
        if c: ans.append((t,S-t-4,4,c))
        v=(v-c)//X
    assert v==0
    return ans

stats=Counter()
first={}
done=set()
pats=((3,1),(2,2),(2,1,1),(2,1),(1,2),(1,1,1),(3,))
start=monotonic()
for r in range(2,12):
    cases={tuple(range(2,r+2)),tuple(range(5,r+5)),tuple(1+2*i for i in range(r))}
    for parts in ((1,2,3),(1,3,7),(2,5,11),(1,2,3,8)):
        p=((0,)*r+parts)[-r:]
        cases.add(tuple(i+j for i,j in enumerate(p)))
    if r<=6:
        cases.update(combinations(range(1,r+3),r))
    completed=0
    for J in sorted(cases):
        levels=sorted({h for h in (1,2,3,J[r//2]-1,J[-1]-2,J[-1]-1) if 0<h<J[-1]})
        experiment(J,levels,pats,stats,first)
        completed+=1
        for key,(jj,H,A,v,full) in list(first.items()):
            if jj not in done:
                ans=direct81(jj)
                print("independent quartic from (8.1), J",jj,"(x,a,b,coefficient)",ans,flush=True)
                done.add(jj)
        if monotonic()-start>210: break
    print("r",r,"lists",completed,"first signed conditional/group signals",first,flush=True)
    if monotonic()-start>210: break
for pat in pats:
    print("pattern",pat,"conditioned signs by ties",
          {t:tuple(stats["conditioned",pat,t,s] for s in (1,0,-1))
           for t in range(pat[0]+1)},
          "full groups (+,0,-)",tuple(stats["full",pat,0,s] for s in (1,0,-1)),flush=True)
```
