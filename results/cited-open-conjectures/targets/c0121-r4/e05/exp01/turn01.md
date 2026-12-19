```python
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement
from math import gcd
from operator import add
from fractions import Fraction

def edge(i,j):
    return (min(i,j),max(i,j))

def cross(e,f):
    i,j=e; k,l=f
    return i<k<j<l or k<i<l<j

@cache
def triangulations(i,j):
    if j-i<2:
        return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((i,k),(k,j)) if e[1]-e[0]>1)))
                 for k in range(i+1,j) for L in triangulations(i,k)
                 for R in triangulations(k,j))

def mul(F,G):
    H=defaultdict(int)
    for x,c in F.items():
        for y,d in G.items():
            H[tuple(map(add,x,y))]+=c*d
    return dict(H)

def chart(h,coordinates,mutable):
    n=len(coordinates)
    zero=(0,)*n
    units={e:tuple(int(i==j) for j in range(n)) for i,e in enumerate(coordinates)}
    @cache
    def p(e):
        if e in units:
            return {units[e]:1}
        i,j=e
        if j==i+1 or e==(0,h-1):
            return {zero:1}
        f=next(f for f in mutable if cross(e,f))
        k,l=f
        H=Counter(mul(p(edge(i,k)),p(edge(j,l))))
        H.update(mul(p(edge(i,l)),p(edge(j,k))))
        return {tuple(a-b for a,b in zip(x,units[f])):c for x,c in H.items()}
    return p

def rows(F):
    S=defaultdict(dict)
    for (q,*off),c in F.items():
        S[tuple(off)][q]=c
    return S

# Both wings are numbered from a=0 to b=h-1, along opposite sides of the cut.
# P=p(a,u)p(v,b), Q=p(a,v)p(u,b), u<=v.  Thus Q-P=z*p(u,v) if u<v.
def wing(h,degree):
    root=(0,h-1)
    diags=[e for e in combinations(range(h),2) if e[1]-e[0]>1 and e!=root]
    counts=Counter()
    witness={}
    objects=0
    for T in triangulations(0,h-1):
        p=chart(h,(root,)+T,T)
        for u,v in combinations_with_replacement(range(1,h-1),2):
            P=mul(p((0,u)),p((v,h-1)))
            Q=mul(p((0,v)),p((u,h-1)))
            check=Counter(P)
            if u<v:
                check.update(mul(p(root),p((u,v))))
            assert dict(check)==Q
            eligible=[e for e in diags if e not in T and
                      not any(e[0]<w<e[1] for w in (u,v))]
            def visit(H,P,Q,start):
                nonlocal objects
                objects+=1
                A,B=rows(P),rows(Q)
                for off,X in A.items():
                    Y=B[off]
                    lo,hi=min(Y),max(Y)
                    g=reduce(gcd,tuple(X.values())+tuple(Y.values()))
                    sig=(u==v,tuple(X.get(q,0)//g for q in range(lo,hi+1)),
                               tuple(Y.get(q,0)//g for q in range(lo,hi+1)))
                    counts[sig]+=1
                    if sig not in witness:
                        witness[sig]=(T,(u,v),H,off,lo,g)
                if len(H)<degree:
                    for i in range(start,len(eligible)):
                        e=eligible[i]
                        if not any(cross(e,f) for f in H):
                            visit(H+(e,),mul(P,p(e)),mul(Q,p(e)),i)
            visit((),P,Q,0)
    print("wing",h,"degree <=",degree,"triangulations",len(triangulations(0,h-1)),
          "wing products with endpoint pairs",objects,"both-allocation rows",sum(counts.values()),
          "normalized signatures",len(counts),flush=True)
    return counts,witness

def conv(a,b):
    s=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):
            s[i+j]+=c*d
    return s

def direct(h,k,left,right):
    TL,(u,v),HL,offL,_,_=left
    TR,(s,t),HR,offR,_,_=right
    N=h+k-2
    r=lambda i:(-i)%N
    re=lambda e:edge(r(e[0]),r(e[1]))
    z=(0,h-1)
    seed=(z,)+TL+tuple(map(re,TR))
    factors=(edge(u,r(s)),edge(v,r(t)))+HL+tuple(map(re,HR))
    assert len(set(seed))==N-3 and not any(cross(e,f) for e,f in combinations(seed,2))
    assert factors[0]!=factors[1] and not any(cross(e,f) for e,f in combinations(factors,2))
    # Prefer a non-cut crossing seed edge: this does not use wing coefficient tables.
    p=chart(N,seed,seed[1:]+seed[:1])
    F={(0,)*len(seed):1}
    for G in sorted((p(e) for e in factors),key=len):
        F=mul(F,G)
    S={x[0]:c for x,c in F.items() if x[1:]==offL+offR}
    print("direct Ptolemy: seed",seed,"factors",factors,"fixed off-cut exponents",offL+offR,
          "full slice",sorted(S.items()),flush=True)
    return S

def join(h,k,L,R):
    C,W=L; D,V=R
    tested=raw=triples=gaps=badlc=baduni=0
    best=None
    for l,n in C.items():
        for r,m in D.items():
            if l[0] and r[0]:
                continue  # would repeat the same crossing diagonal
            A,B=conv(l[1],r[2]),conv(l[2],r[1])
            S=[a+b for a,b in zip(A,B)]
            tested+=1
            raw+=n*m
            i=next(i for i,c in enumerate(S) if c)
            j=max(i for i,c in enumerate(S) if c)
            gap=0 in S[i:j+1]
            valley=False
            down=False
            for x,y in zip(S,S[1:]):
                valley |= down and x<y
                down |= x>y
            bad=False
            for idx,(a,b,c) in enumerate(zip(S,S[1:],S[2:]),1):
                if a*c:
                    triples+=1
                    bad |= b*b<a*c
                    if best is None or b*b*best[1]<a*c*best[0]:
                        best=(b*b,a*c,l,r,idx,S,A,B)
            gaps+=gap; badlc+=bad; baduni+=valley
            if gap or bad or valley:
                print("HIT",h,k,"left",W[l],"right",V[r],"allocation rows",A,B,
                      "full normalized row",S,flush=True)
                actual=direct(h,k,W[l],V[r])
                shift=W[l][-2]+V[r][-2]-2; scale=W[l][-1]*V[r][-1]
                assert actual=={i+shift:scale*c for i,c in enumerate(S) if c}
                return True
    print("join",h,k,"signature pairs",tested,"represented two-allocation slices",raw,
          "positive-endpoint triples (signature pairs)",triples,
          "gap/LC failure/unimodality failure",gaps,badlc,baduni,flush=True)
    if best:
        num,den,l,r,idx,S,A,B=best
        print("minimum B^2/(AC)",Fraction(num,den),"at normalized index",idx,
              "allocation rows",A,B,"wing witnesses",W[l],V[r],flush=True)
        actual=direct(h,k,W[l],V[r])
        shift=W[l][-2]+V[r][-2]-2; scale=W[l][-1]*V[r][-1]
        assert actual=={i+shift:scale*c for i,c in enumerate(S) if c}
    return False

hex3=wing(6,3)
if not join(6,6,hex3,hex3):
    oct1=wing(8,1)
    join(6,8,hex3,oct1)
```
