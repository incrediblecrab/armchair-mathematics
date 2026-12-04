```python
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement
from math import gcd

# Wing-local test of the two-allocation hypothesis. If P <=lr Q <=lr zP
# on every wing, convolution gives X <=lr zY and Y <=lr zX for the two
# allocations X=P_L Q_R, Y=Q_L P_R. This would explain the join results
# without testing a quadratic at every pair of wing rows.
BASE = 4096

def edge(i,j):
    return min(i,j),max(i,j)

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
    for x,c in P.items():
        for y,d in Q.items():
            H[x+y]+=c*d
    return H

def chart(h,T):
    root=(0,h-1)
    units={e:BASE**i for i,e in enumerate((root,)+T)}
    @cache
    def p(e):
        if e in units:
            return {units[e]:1}
        i,j=e
        if j==i+1:
            return {0:1}
        f=next(d for d in T if cross(e,d))
        k,l=f
        H=mul(p(edge(i,k)),p(edge(j,l)))
        for x,c in mul(p(edge(i,l)),p(edge(j,k))).items():
            H[x]+=c
        return {x-units[f]:c for x,c in H.items()}
    return p

def rows(F):
    S=defaultdict(dict)
    for x,c in F.items():
        off,q=divmod(x,BASE)
        assert q<BASE//2
        S[off][q]=c
    return S

def decode(x,n):
    out=[]
    for _ in range(n):
        q=(x+BASE//2)%BASE-BASE//2
        out.append(q)
        x=(x-q)//BASE
    assert x==0
    return tuple(out)

def prim(a):
    a=list(a)
    while a and not a[-1]:
        a.pop()
    if not a:
        return ()
    g=reduce(gcd,a)
    return tuple(x//g for x in a)

def negrem(a,b):
    # Negative Euclidean remainder, up to a strictly positive rational factor.
    while a and len(a)>=len(b):
        d=len(a)-len(b)
        s=abs(b[-1]); t=a[-1]*(1 if b[-1]>0 else -1)
        a=prim([s*x-(t*b[i-d] if i>=d else 0) for i,x in enumerate(a)])
    return tuple(-x for x in a)

@cache
def all_real(a):
    if len(a)<=2:
        return True
    b=prim(i*a[i] for i in range(1,len(a)))
    chain=[a,b]
    while True:
        r=negrem(chain[-2],chain[-1])
        if not r:
            break
        chain.append(r)
    def variations(minus):
        signs=[(p[-1]>0) ^ (minus and len(p)%2==0) for p in chain]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    return variations(True)-variations(False)==len(a)-len(chain[-1])

@cache
def pick(a,b):
    # a/b maps the upper half-plane into its closure iff its signed
    # Euclidean continued fraction has affine quotients of nonnegative slope.
    while b:
        d=len(a)-len(b)
        if d>1 or (d==1 and a[-1]*b[-1]<0):
            return False
        a,b=b,negrem(a,b)
    return True

def interval_lc(a):
    inds=[i for i,c in enumerate(a) if c]
    return (len(inds)==inds[-1]-inds[0]+1 and
            all(y*y>=x*z for x,y,z in zip(a,a[1:],a[2:])))

def lr(a,b):
    # All minors, including the zero-padded boundaries.
    n=max(len(a),len(b))
    a=a+(0,)*(n-len(a)); b=b+(0,)*(n-len(b))
    return all(a[i]*b[j]>=b[i]*a[j] for i in range(n) for j in range(i+1,n))

@cache
def profile(P,Q):
    a,b=prim(P),prim(Q)
    lc=interval_lc(a) and interval_lc(b)
    pos=lc and lr(a,b) and lr(b,(0,)+a)
    neg=lc and lr(b,a) and lr(a,(0,)+b)
    real=all_real(a) and all_real(b)
    up=real and pick(b,a)
    dn=real and pick(tuple(-c for c in b),a)
    return pos,neg,up,dn,real,lc

def wing(h,degree):
    root=(0,h-1)
    diags=[e for e in combinations(range(h),2) if e[1]-e[0]>1 and e!=root]
    hist=Counter(); objects=0; raw=set(); example={}
    for T in triang(0,h-1):
        dual=tuple(sorted((h-1-j,h-1-i) for i,j in T))
        if T>dual:
            continue
        mult=1+(T<dual)
        p=chart(h,T)
        for u,v in combinations_with_replacement(range(1,h-1),2):
            P=mul(p((0,u)),p((v,h-1)))
            Q=mul(p((0,v)),p((u,h-1)))
            check=Counter(P)
            if u!=v:
                check.update({x+1:c for x,c in p((u,v)).items()})
            assert check==Q
            eligible=[e for e in diags if e not in T and
                      not any(e[0]<w<e[1] for w in (u,v))]
            def visit(H,P,Q,start):
                nonlocal objects
                objects+=mult
                A,B=rows(P),rows(Q)
                for off,ps in A.items():
                    qs=B[off]; lo,hi=min(qs),max(qs)
                    g=reduce(gcd,tuple(ps.values())+tuple(qs.values()))
                    X=tuple(ps.get(i,0)//g for i in range(lo,hi+1))
                    Y=tuple(qs.get(i,0)//g for i in range(lo,hi+1))
                    flags=profile(X,Y)
                    sig=(u==v,flags)
                    hist[sig]+=mult
                    raw.add((u==v,X,Y))
                    score=(len(H),len(X),sum(X)+sum(Y))
                    if sig not in example or score<example[sig][0]:
                        example[sig]=(score,(T,(u,v),H,decode(off,h-3),lo,g,X,Y))
                if len(H)<degree:
                    for i in range(start,len(eligible)):
                        e=eligible[i]
                        if not any(cross(e,d) for d in H):
                            visit(H+(e,),mul(P,p(e)),mul(Q,p(e)),i)
            visit((),P,Q,0)
        p.cache_clear()
    print("wing",h,"degree <=",degree,"objects",objects,"both-allocation rows",sum(hist.values()),
          "signatures",len(raw),flush=True)
    print("flags: LR forward/backward, Pick up/down, both real-rooted, both interval LC",flush=True)
    for (same,flags),n in sorted(hist.items()):
        print("same endpoints",same,"flags",tuple(map(int,flags)),"rows",n,
              "minimal representative",example[same,flags][1],flush=True)
    return hist

def join(h,k,L,R):
    counts=Counter()
    for (same,f),n in L.items():
        for (same2,g),m in R.items():
            if same and same2:
                continue
            lr_ok=(f[0] and g[0]) or (f[1] and g[1])
            pick_ok=(f[2] and g[2]) or (f[3] and g[3])
            counts[lr_ok,pick_ok]+=n*m
    print("join",h,k,"physical rows classified by (LR certificate, real-root certificate)",
          dict(counts),"unresolved",counts[False,False],flush=True)

assert all_real((1,2,1)) and not all_real((1,1,1))
assert all_real((1,4,6,4,1)) and not all_real((1,2,3,2,1))
assert pick((1,2),(1,1)) and not pick((-1,-2),(1,1))
assert not pick((3,1),(1,1)) and pick((-3,-1),(1,1))

H=wing(6,8)
join(6,6,H,H)
O=wing(8,3)
join(6,8,H,O)
```
