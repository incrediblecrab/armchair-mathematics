```python
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement
from math import gcd
from sympy.polys.domains import ZZ
from sympy.polys.euclidtools import dup_inner_gcd

BASE = 4096
def edge(i,j):
    return min(i,j), max(i,j)

def cross(e,f):
    i,j=e; k,l=f
    return i<k<j<l or k<i<l<j

@cache
def triang(i,j):
    if j-i<2:
        return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((i,k),(k,j)) if e[1]-e[0]>1)))
                 for k in range(i+1,j) for L in triang(i,k) for R in triang(k,j))

def mul(P,Q):
    H=defaultdict(int)
    for x,a in P.items():
        for y,b in Q.items():
            H[x+y]+=a*b
    return H

def chart(h,coords,mutable):
    units={e:BASE**i for i,e in enumerate(coords)}
    @cache
    def p(e):
        if e in units:
            return {units[e]:1}
        i,j=e
        if j==i+1 or e==(0,h-1):
            return {0:1}
        f=next(d for d in mutable if cross(e,d))
        k,l=f
        H=mul(p(edge(i,k)),p(edge(j,l)))
        for x,c in mul(p(edge(i,l)),p(edge(j,k))).items():
            H[x]+=c
        return {x-units[f]:c for x,c in H.items()}
    return p

def decode(x,n):
    out=[]
    for _ in range(n):
        q=(x+BASE//2)%BASE-BASE//2
        out.append(q)
        x=(x-q)//BASE
    assert x==0
    return tuple(out)

def rows(P):
    S=defaultdict(dict)
    for x,c in P.items():
        off,q=divmod(x,BASE)
        assert q<BASE//2
        S[off][q]=c
    return S

def conv(a,b):
    s=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,d in enumerate(b):
                s[i+j]+=c*d
    return tuple(s)

def properties(s):
    i=next(i for i,c in enumerate(s) if c)
    j=max(i for i,c in enumerate(s) if c)
    gap=0 in s[i:j+1]
    bad=any(b*b<a*c for a,b,c in zip(s,s[1:],s[2:]))
    down=False
    for a,b in zip(s,s[1:]):
        if down and b>a:
            return gap,bad,True
        down |= a>b
    return gap,bad,False

# Strip a common polynomial only if its coefficients are nonnegative, LC,
# and gap-free; convolution with it then preserves both required properties.
@cache
def core(P,Q):
    p=list(reversed(P))
    while not p[0]:
        p.pop(0)
    q=list(reversed(Q))
    while not q[0]:
        q.pop(0)
    h,a,b=dup_inner_gcd(p,q,ZZ)
    H,A,B=(tuple(map(int,reversed(f))) for f in (h,a,b))
    if min(H+A+B)<0 or any(properties(H)):
        H,A,B=(1,),P,Q
    assert conv(H,A)[:len(p)]==P[:len(p)]
    assert conv(H,B)==Q
    t=max(len(A),len(B))
    A=A+(0,)*(t-len(A))
    B=B+(0,)*(t-len(B))
    # Keep physical relative scaling separately; test arbitrary positive
    # weighting as a stronger way to certify an entire group of joins.
    g=reduce(gcd,A); k=reduce(gcd,B)
    return tuple(x//g for x in A),tuple(x//k for x in B),g,k,H

def wings(h,degree):
    root=(0,h-1)
    diags=[e for e in combinations(range(h),2) if e[1]-e[0]>1 and e!=root]
    C=Counter(); W={}; total=0; raw=set()
    for T in triang(0,h-1):
        p=chart(h,(root,)+T,T)
        for u,v in combinations_with_replacement(range(1,h-1),2):
            P=mul(p((0,u)),p((v,h-1)))
            Q=mul(p((0,v)),p((u,h-1)))
            E=Counter(P)
            if u!=v:
                E.update({x+1:c for x,c in p((u,v)).items()})
            assert E==Q
            eligible=[e for e in diags if e not in T and
                      not any(e[0]<w<e[1] for w in (u,v))]
            def visit(H,P,Q,start):
                nonlocal total
                total+=1
                A,B=rows(P),rows(Q)
                for off,ps in A.items():
                    qs=B[off]
                    lo,hi=min(qs),max(qs)
                    g=reduce(gcd,tuple(ps.values())+tuple(qs.values()))
                    X=tuple(ps.get(i,0)//g for i in range(lo,hi+1))
                    Y=tuple(qs.get(i,0)//g for i in range(lo,hi+1))
                    raw.add((u==v,X,Y))
                    a,b,_,_,_=core(X,Y)
                    sig=(u==v,a,b)
                    C[sig]+=1
                    if sig not in W:
                        W[sig]=(T,(u,v),H,decode(off,h-3),lo,g,X,Y)
                if len(H)<degree:
                    for i in range(start,len(eligible)):
                        e=eligible[i]
                        if not any(cross(e,f) for f in H):
                            visit(H+(e,),mul(P,p(e)),mul(Q,p(e)),i)
            visit((),P,Q,0)
    print("wing",h,"degree",degree,"objects",total,"both rows",sum(C.values()),
          "raw signatures",len(raw),"reduced signatures",len(C),
          "reduced lengths",sorted(Counter(len(s[1]) for s in C).items()),flush=True)
    return C,W

def direct(h,k,left,right):
    TL,(u,v),HL,offL,_,_,_,_=left
    TR,(s,t),HR,offR,_,_,_,_=right
    N=h+k-2
    r=lambda i:(-i)%N
    re=lambda e:edge(r(e[0]),r(e[1]))
    z=(0,h-1)
    seed=(z,)+TL+tuple(map(re,TR))
    factors=(edge(u,r(s)),edge(v,r(t)))+HL+tuple(map(re,HR))
    assert factors[0]!=factors[1] and not any(cross(e,f) for e,f in combinations(factors,2))
    p=chart(N,seed,seed[1:]+seed[:1])
    F={0:1}
    for G in sorted((p(e) for e in factors),key=len):
        F=mul(F,G)
    off=offL+offR
    target=sum(c*BASE**(i+1) for i,c in enumerate(off))
    out={x-target:c for x,c in F.items() if -BASE//2<x-target<BASE//2}
    print("direct seed",seed,"factors",factors,"off",off,"slice",sorted(out.items()),flush=True)
    return out

@cache
def co(a,b):
    return conv(a,b)

def join(h,k,L,R):
    C,W=L; D,V=R
    tally=Counter(); reasons=Counter(); first=None
    for l,n in C.items():
        for r,m in D.items():
            if l[0] and r[0]:
                continue
            A,B=co(l[1],r[2]),co(l[2],r[1])
            s=tuple(x+y for x,y in zip(A,B))
            gap,_,_=properties(s)
            fails=gap
            if gap:
                reasons["support gaps"]+=1
            for i in range(1,len(s)-1):
                a,b,c=A[i-1:i+2]; d,e,f=B[i-1:i+2]
                # Determinant of A+tB equals I+Jt+Kt².
                I=b*b-a*c; J=2*b*e-a*f-d*c; K=e*e-d*f
                if I<0 or K<0 or (J<0 and J*J>4*I*K):
                    fails=True
                    reasons["quadratics negative somewhere"]+=1
                    break
            tally["core pairs"]+=1
            tally["physical slices"]+=n*m
            if fails:
                tally["unproved pairs"]+=1
                tally["unproved physical slices"]+=n*m
                left,right=W[l],V[r]
                A0=conv(left[-2],right[-1])
                B0=conv(left[-1],right[-2])
                S=tuple(x+y for x,y in zip(A0,B0))
                genuine=any(properties(S))
                if first is None:
                    first=(l,r,A,B,S,left,right)
                if genuine:
                    print("physical failure",properties(S),"wing witnesses",left,right,flush=True)
                    out=direct(h,k,left,right)
                    shift=left[4]+right[4]-2
                    assert out=={i+shift:c*left[5]*right[5] for i,c in enumerate(S) if c}
                    return True
    print("join",h,k,"arbitrary positive relative weight and LC convolution test",dict(tally),
          "unproved reasons",dict(reasons),flush=True)
    if first:
        print("first uncertified core (not a counterexample)",first,flush=True)
    return False

H=wings(6,5)
if not join(6,6,H,H):
    O=wings(8,2)
    join(6,8,H,O)
```
