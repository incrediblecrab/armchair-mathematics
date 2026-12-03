```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, factorial, prod
from time import monotonic

# Pure four-mark groups. D_i is the forward difference in j_i, with
# all path weights held fixed. Express the group as K(D) Delta(J).
# Replace a signed stay by the exact positive local rule
# E^k D^p -> (j-h+p) E^(k+1) D^p + k E^k D^(p+1), E=1+D.
# Ask whether K is Schubert-positive in the REVERSED column variables.
# A degree-d Schubert coefficient is an iterated divided difference
# of length d evaluated at zero. This also probes the coinvariant
# algebra: positive-degree symmetric operators annihilate Delta.
@cache
def local(j, hs):
    paths = {(0,0): 1}
    for h in reversed(hs):
        v = defaultdict(int)
        for (k,p),c in paths.items():
            v[k+1,p] += (j-h+p)*c
            if k:
                v[k,p+1] += k*c
        paths = v
    out = [0]*(len(hs)+1)
    for (k,p),c in paths.items():
        for q in range(k+1):
            out[p+q] += c*comb(k,q)
    return tuple(out)

def symbol(J,levels,mult):
    r = len(J)
    target = tuple(mult)
    s = sum(mult)
    z = (0,)*len(levels)
    dp = {z:{0:1}}
    for i,j in enumerate(reversed(J)):
        options = [((),z,(1,))]
        eligible = [a for a,h in enumerate(levels) if j>h]
        for k in range(1,len(eligible)+1):
            for A in combinations(eligible,k):
                add = tuple(int(a in A) for a in range(len(levels)))
                options.append((A,add,local(j,tuple(levels[a] for a in A))))
        nxt = {}
        for used,p in dp.items():
            for _,add,f in options:
                new = tuple(a+b for a,b in zip(used,add))
                if any(a>b for a,b in zip(new,target)):
                    continue
                q = nxt.setdefault(new,defaultdict(int))
                for d,c in enumerate(f):
                    if c:
                        inc = d << (3*i)
                        for m,v in p.items():
                            q[m+inc] += c*v
        dp = nxt
    return dp[target]

def schubert(J,K,stats,pattern):
    r = len(J)
    first = None
    samples = []
    # In a reduced-word recursion only DISTINCT permutations count as
    # coordinates. Nonreduced words act by zero in the nilCoxeter algebra.
    layer = {tuple(range(r)):K}
    for d in range(5):
        nxt = {}
        for perm,p in layer.items():
            c = p.get(0,0)
            stats[pattern,d,(c>0)-(c<0)] += 1
            if c<0 and first is None:
                first = (d,perm,c)
            if d==4:
                continue
            for i in range(r-1):
                if perm[i]>perm[i+1]:
                    continue
                new = perm[:i]+(perm[i+1],perm[i])+perm[i+2:]
                if new in nxt:
                    continue
                q = defaultdict(int)
                off = 3*i
                for m,w in p.items():
                    a,b = (m>>off)&7,(m>>(off+3))&7
                    if a==b: continue
                    t = m-(a<<off)-(b<<(off+3))
                    sign = 1 if a>b else -1
                    for k in range(min(a,b),max(a,b)):
                        n = t+(k<<off)+((a+b-1-k)<<(off+3))
                        q[n] += sign*w
                nxt[new] = {m:w for m,w in q.items() if w}
        layer = nxt
    return first

def group_by_differences(J,K):
    r=len(J)
    @cache
    def vd(exp):
        for i,k in enumerate(exp):
            if k:
                low=exp[:i]+(k-1,)+exp[i+1:]
                # Recursive differences with translated evaluation sites.
                break
        else:
            return prod(J[l]-J[i] for l in range(r) for i in range(l))
        return evaldiff(J,exp)
    @cache
    def evaldiff(n,exp):
        for i,k in enumerate(exp):
            if k:
                low=exp[:i]+(k-1,)+exp[i+1:]
                up=n[:i]+(n[i]+1,)+n[i+1:]
                return evaldiff(up,low)-evaldiff(n,low)
        return prod(n[l]-n[i] for l in range(r) for i in range(l))
    return sum(c*vd(tuple((m>>(3*i))&7 for i in reversed(range(r)))) for m,c in K.items())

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
    assert not v
    return ans

stats=Counter()
first={}
seen={}
ngroups=Counter()
start=monotonic()
patterns=((2,2),(2,1,1),(1,2,1),(3,1),(1,1,1,1),(1,1,2),(1,3),(4,))
for r in range(2,10):
    cases={tuple(range(3,r+3)),tuple(1+2*i for i in range(r))}
    for parts in ((1,2,3),(1,3,7),(2,5,11),(1,2,9,10)):
        p=((0,)*r+parts)[-r:]
        cases.add(tuple(i+u for i,u in enumerate(p)))
    for J in sorted(cases):
        pool=sorted({h for h in (1,2,3,4,J[r//2]-1,J[-1]-2,J[-1]-1) if 0<h<J[-1]})
        for pat in patterns:
            hs=[H for H in combinations(pool,len(pat))
                if all(n<=sum(j>h for j in J) for h,n in zip(H,pat))]
            # Include both close and far apart mark thresholds.
            for H in sorted(set(hs[:2]+hs[len(hs)//2:len(hs)//2+2]+hs[-2:])):
                K=symbol(J,H,pat)
                bad=schubert(J,K,stats,pat)
                ngroups[pat]+=1
                if bad and pat not in first:
                    g=group_by_differences(J,K)
                    first[pat]=(J,H,bad,g)
                    print("negative auxiliary Schubert coordinate: pattern,J,levels,(degree,perm,c),actual group",
                          pat,J,H,bad,g,flush=True)
                    if J not in seen:
                        seen[J]=direct81(J)
                        print("direct (8.1), J",J,"(x,a,b,coefficient)",seen[J],flush=True)
            if monotonic()-start>210: break
        if monotonic()-start>210: break
    print("r",r,"cumulative groups per pattern",dict(ngroups),"negative patterns",list(first),flush=True)
    if monotonic()-start>210: break
for pat in patterns:
    print("pattern",pat,"Schubert signs (+,0,-) by degree 0..4",
          [tuple(stats[pat,d,s] for s in (1,0,-1)) for d in range(5)],flush=True)
```
