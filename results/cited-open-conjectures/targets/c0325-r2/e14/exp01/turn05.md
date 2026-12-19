```python
from functools import lru_cache
from itertools import combinations
from collections import Counter

# Dualize the 11 blues and send a largest collinear set L to infinity.
# If |L|=k, W_B = (k-1)+k*(11-k)+sum(s-1), the sum over secants
# of the exterior points whose directions are not in L. Turn 3 gives
# W_R>=17 for b=11; full Melchior therefore gives W_B<=35.
# Enumerate allowable projection sweeps of the <=7 exterior points.
# No assumption that the sweep is stretchable is made.
def bits(x):
    while x:
        v=x&-x
        yield v.bit_length()-1
        x-=v

def canon(n,T):
    T=tuple(T)
    E=frozenset(T)
    inc=[[t for t in T if t>>i&1] for i in range(n)]
    twin=[[all((t>>j&1) or (t^(1<<i)^(1<<j)) in E for t in inc[i])
           and all((t>>i&1) or (t^(1<<i)^(1<<j)) in E for t in inc[j])
           for j in range(n)] for i in range(n)]
    def f(G):
        while True:
            new=[]
            for g in G:
                d={}
                for i in bits(g):
                    s=tuple(sorted(tuple((t&a).bit_count() for a in G) for t in inc[i]))
                    d[s]=d.get(s,0)|(1<<i)
                new.extend(d[s] for s in sorted(d))
            if len(new)==len(G): break
            G=new
        cand=[(g.bit_count(),k) for k,g in enumerate(G) if g.bit_count()>1]
        if not cand:
            v=[g.bit_length()-1 for g in G]
            return tuple(sorted(sum(((t>>i)&1)<<j for j,i in enumerate(v)) for t in T))
        _,k=min(cand)
        out=None
        seen=[]
        for i in bits(G[k]):
            if any(twin[i][j] for j in seen): continue
            seen.append(i)
            z=f(G[:k]+[1<<i,G[k]^(1<<i)]+G[k+1:])
            if out is None or z<out: out=z
        return out
    return f([(1<<n)-1])

def skeletons(n,k,Wmax):
    m=n-k
    goal=tuple(range(m-1,-1,-1))
    start=goal[::-1]
    slack=Wmax-(k-1)-k*m
    @lru_cache(None)
    def moves(p):
        free=[]; paid=[]
        for cuts in range(1,1<<(m-1)):
            if any(cuts>>i&1 and p[i]>p[i+1] for i in range(m-1)): continue
            q=list(p); G=[]; i=0
            while i<m:
                j=i
                while j+1<m and cuts>>j&1: j+=1
                if j>i:
                    G.append(sum(1<<u for u in p[i:j+1]))
                    q[i:j+1]=p[i:j+1][::-1]
                i=j+1
            g=tuple(sorted(G)); mx=max(t.bit_count() for t in g)
            if mx<k: free.append((tuple(q),g))
            # Parallel secants of an unmarked direction may be processed
            # one block at a time: they use disjoint adjacent intervals.
            if len(g)==1 and mx<=k and mx-1<=slack: paid.append((tuple(q),g[0],mx-1))
        return free,paid
    @lru_cache(None)
    def ok(p,d,s):
        if p==goal: return True
        free,paid=moves(p)
        return ((d>0 and any(ok(q,d-1,s) for q,g in free))
                or any(c<=s and ok(q,d,s-c) for q,t,c in paid))
    raw=set()
    def visit(p,d,s,G,T):
        if p==goal:
            raw.add((tuple(sorted(G)),tuple(sorted(T))))
            return
        free,paid=moves(p)
        if d:
            for q,g in free:
                if ok(q,d-1,s): visit(q,d-1,s,G+(g,),T)
        if G:  # cyclically start at an active marked direction
            for q,t,c in paid:
                if c<=s and ok(q,d,s-c):
                    visit(q,d,s-c,G,T+((t,) if c>=2 else ()))
    # If all marked directions were inactive, the off-L secants
    # alone would cost >=m-1, attained only when all m are collinear.
    assert slack<m-1
    visit(start,k,slack,(),())
    out=set()
    for G,T in raw:
        F=T+(((1<<k)-1)<<m,)+tuple(t|(1<<(m+i)) for i,g in enumerate(G) for t in g)
        out.add(canon(n,F))
    return len(raw),out

def allflats(n,T):
    return tuple(T)+tuple(p for i,j in combinations(range(n),2)
                          if not any((t&(p:=(1<<i)|(1<<j)))==p for t in T))

def geometry_screen(n,T):
    full=(1<<n)-1
    F=allflats(n,T)
    # Melchior on every blue subfamily; pencil subsets are exempt.
    for S in range(1,full+1):
        m=S.bit_count()
        if m<3 or any(S&t==S for t in T): continue
        M=m*(m-1)//2
        for t in T:
            s=(S&t).bit_count()
            if s>=3: M+=3-s-s*(s-1)//2
        if M<3: return False
    # Ungar on every exterior subset, with every secant as line at infinity.
    # An unmarked secant gives at most one additional direction.
    for L in F:
        ext=full^L
        S=ext
        while S:
            m=S.bit_count()
            if m>=4 and not any(S&t==S for t in T):
                dirs=0; extra=0
                for t in F:
                    if (t&S).bit_count()<2: continue
                    if t&L: dirs|=t&L
                    else: extra+=1
                if dirs.bit_count()+extra<2*(m//2): return False
            S=(S-1)&ext
    return True

for k in range(4,8):
    raw,A=skeletons(11,k,35)
    B=[T for T in A if geometry_screen(11,T)]
    hist=Counter(55-sum((s:=t.bit_count())*(s-1)//2-(s-1) for t in T) for T in B)
    print("b=11, largest blue pencil",k,"sweep diagrams with ordered initial exterior labels",raw,
          "projective isotypes",len(A),"after subset Melchior and all-pencil subset direction bounds",len(B),
          "W_B histogram",sorted(hist.items()),flush=True)
```
