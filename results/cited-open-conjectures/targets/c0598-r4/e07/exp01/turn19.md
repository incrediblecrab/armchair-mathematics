```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def symp(p):
    pts = [v for v in product(range(p), repeat=4)
           if any(v) and next(a for a in v if a) == 1]
    def form(x,y):
        return (x[0]*y[2]+x[1]*y[3]-x[2]*y[0]-x[3]*y[1]) % p
    G = [sum(1<<j for j,y in enumerate(pts) if form(x,y)) for x in pts]
    return pts,G

def paths(G,k):
    F=(1<<len(G))-1
    def go(x,U,d):
        z=G[x]&U
        if d==1: return z.bit_count()
        return sum(go(y,U&~G[x],d-1) for y in bits(z))
    return sum(go(x,F^(1<<x),k-1) for x in range(len(G)))//2

def anchored(G,A,B):
    n=len(G); F=(1<<n)-1; N=[s|1<<v for v,s in enumerate(G)]
    Q=F&~(A|B)
    S=[Q&~t for t in N]
    targets={Q&~(N[a]|N[b]) for a in bits(A) for b in bits(B)}
    memo={0:0}
    def reach(m):
        if m not in memo: memo[m]=reach(m&(m-1))|N[(m&-m).bit_length()-1]
        return memo[m]
    hist=[]
    while True:
        hist.append(sum(m.bit_count() for m in S))
        ok=[]
        for sy in S:
            u=Q
            for t in targets: u &= reach(t&sy)
            ok.append(u)
        T=[]
        for x,s in enumerate(S):
            for y in bits(N[x]): s &= ok[y]
            T.append(s)
        if T==S: break
        S=T
    sizes=[(m&t).bit_count() for m in S for t in targets]
    return hist,(min(sizes),max(sizes))

def crown(m):
    a=(1<<m)-1
    return [((a^(1<<i))<<m) for i in range(m)]+[a^(1<<i) for i in range(m)]

def center(G,S):
    for x in bits(S):
        d=(1<<x)|(G[x]&S); missing=S&~d
        for y in bits(d&~(1<<x)):
            missing &= ~G[y]
            if not missing: break
        if not missing: return x
    return None

def connected(G,S):
    seen=S&-S
    while True:
        d=seen
        for y in bits(seen): d |= G[y]&S
        if d==seen: return d==S
        seen=d

def multipartite(G,S):
    # The nonadjacency relation, with equality included, is an equivalence.
    while S:
        x=(S&-S).bit_length()-1
        part=S&~G[x]
        if any((S&~G[v])!=part for v in bits(part)): return False
        S^=part
    return True

for p in (2,3):
    V,G=symp(p); n=len(G); F=(1<<n)-1
    assert all(multipartite(G,F&~(row|1<<x)) for x,row in enumerate(G))
    # For any restriction having a center u of eccentricity <=2,
    # its star dominates and its exterior remains complete multipartite.
    # Start the mobile cop anywhere in that exterior. A safe robber
    # is in the same part; choose opposite anchors covering the robber
    # while the mobile cop passes. Every reply is then threatened.
    print('ambient q',p,'order',n,'P5,P6',paths(G,5),paths(G,6),
          'representative star fixed point',anchored(G,1,G[0]),flush=True)
    if p==2:
        outcomes=Counter()
        for S in range(1,F+1):
            if not connected(G,S): continue
            u=center(G,S)
            if u is None: outcomes['no center',S.bit_count()]+=1
            else: outcomes['center exists']+=1
        print('independent all-subset scan q=2',dict(outcomes),flush=True)

    # Every connected no-center induced subgraph has a pair u,v at
    # distance >2. The pair is orthogonal, extends to a symplectic
    # basis, and can thus be fixed as e0,e1. No common neighbor can be
    # selected. A third point of <u,v> would be a center: it sees all
    # allowed off-line points, and each selected line point has a neighbor.
    u=(1,0,0,0); v=(0,1,0,0)
    def norm(w):
        s=pow(next(a for a in w if a),-1,p)
        return tuple(a*s%p for a in w)
    L=[V.index(norm((a,b,0,1))) for a,b in product(range(p),repeat=2)]
    R=[V.index(norm((a,b,1,0))) for a,b in product(range(p),repeat=2)]
    inds=[V.index(u),V.index(v)]+L+R
    H=[sum(1<<j for j,w in enumerate(inds) if G[y]>>w&1) for y in inds]
    z=p*p; block=(1<<z)-1
    c=Counter(); fixed=Counter()
    for a in range(1,1<<z):
        for b in range(1,1<<z):
            S=3|(a<<2)|(b<<(2+z))
            if not connected(H,S): continue
            c['connected with fixed far pair']+=1
            if center(H,S) is not None: continue
            m=S.bit_count()//2
            left=1|(a<<2)
            right=2|(b<<(2+z))
            assert left.bit_count()==right.bit_count()==m
            assert all(not H[x]&own and (H[x]&opp).bit_count()==m-1
                       for own,opp in ((left,right),(right,left)) for x in bits(own))
            fixed[m]+=1
    farpairs=sum(n-1-s.bit_count() for s in G)//2
    assert all((farpairs*k)%m==0 for m,k in fixed.items())
    print('q',p,'fixed-pair scan',dict(c),'no-center crowns by half-order',dict(fixed),
          'distinct no-center subsets in entire ambient graph',
          {m:farpairs*k//m for m,k in fixed.items()},flush=True)

for m in range(3,10):
    G=crown(m)
    if m==3:
        # All bicliques in C6 are contained in a star, none dominating.
        N=[s|1<<v for v,s in enumerate(G)]
        assert all(any(not (t&s) for t in N) for s in N)
        # Exact unrestricted rows, unordered initial placements, passes allowed.
        for k in (1,2):
            from functools import reduce
            from operator import and_,or_
            F=63
            placements=list(combinations_with_replacement(range(6),k))
            W={c:F&~reduce(or_,(N[x] for x in c)) for c in placements}
            hist=[]
            while True:
                hist.append((sum(map(bool,W.values())),sum(z.bit_count() for z in W.values())))
                reach={c:reduce(or_,(N[r] for r in bits(s)),0) for c,s in W.items()}
                T={c:s&reduce(and_,(reach[tuple(sorted(d))] for d in product(*(bits(N[x]) for x in c))))
                   for c,s in W.items()}
                if T==W: break
                W=T
            print('C6 unrestricted',k,hist,flush=True)
    else:
        A=3; B=((1<<m)-4)<<m
        print('crown half-order',m,'P5,P6',paths(G,5),paths(G,6),
              'two labels vs complementary labels, restricted',anchored(G,A,B),flush=True)
```
