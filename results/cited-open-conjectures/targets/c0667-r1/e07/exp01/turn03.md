```python
from math import isqrt
from functools import lru_cache
from itertools import product
from collections import defaultdict, Counter

# Self-contained: no files from earlier runs are needed.
Q,A,B,W,V = 2**64,2**20,128,2**120,2**48
def cd(a,b): return -(-a//b)
def sr(a):
    t=isqrt(a)
    return t+(t*t!=a)

def inertia(load,a):
    # At z=a/Q>0 eliminate the pendant leaves, then scale the
    # tridiagonal Schur matrix by a*Q. Count eigenvalues strictly above z.
    u,v,sg,c=0,1,1,0
    aa,qq=a*a,Q*Q
    for s in load:
        u,v=v,(aa-s*qq)*v-aa*qq*u
        if v:
            t=1 if v>0 else -1
            c+=t!=sg
            sg=t
    return c

@lru_cache(None)
def root(load,j):
    l,u=0,8*Q
    while u-l>1:
        m=(l+u)//2
        if inertia(load,m)>=j: l=m
        else: u=m
    return l,u

def gap(load):
    l,u=root(load,1)
    a,b=root(load,2)
    return l-b,u-a

@lru_cache(None)
def broom(d,b):
    def below(a):
        u,v=0,1
        for _ in range(d): u,v=v,a*v-A*A*u
        return (a*a-b*A*A)*v<a*A*A*u
    l,u=2*A,7*A
    if not below(l): return 0,l
    while u-l>1:
        m=(l+u)//2
        if below(m): l=m
        else: u=m
    return l,u

@lru_cache(None)
def phi(s): return 2*A+sr((s*s+4)*A*A)

@lru_cache(None)
def coarse(h,d,s):
    b=h-d-1
    l=broom(d,b-s)[0]
    u=min(broom(d,b)[1],sr((h-1)*A*A),(b-s+(d>0))*A)
    for t in range(1,s+1):
        deg=(b-t+(d>0))*A
        v=phi(t)
        f=t+(d>=2)
        z=cd(deg+v+sr((deg-v)**2+4*f*A*A),2)
        u=min(u,sr(z*A))
    return l,u

@lru_cache(None)
def stripped(d,b,t):
    # Keep t misplaced child edges; move every other misplaced child to
    # the original Perron maximum. Label retained children topologically.
    m=1+d+b-t
    base=tuple(range(d))+(0,)*(b-t)
    targets=list(range(1,1+d+min(t,b-t)))
    out=set()
    for ps in product(*(targets+list(range(m,m+i)) for i in range(t))):
        kids=[[] for _ in range(m+t)]
        for i,p in enumerate(base+ps,1): kids[p].append(i)
        code=[None]*len(kids)
        for i in reversed(range(len(kids))):
            code[i]=tuple(sorted(code[j] for j in kids[i]))
        out.add(code[0])
    return tuple(out)

@lru_cache(maxsize=160000)
def pivot(T,x):
    num,den=x,1
    for ch in T:
        u,v=pivot(ch,x)
        if not u: return 0,1
        num,den=num*u-A*A*den*v,den*u
        if num<=0: return 0,1
    return num,den

@lru_cache(None)
def stripped_upper(d,b,t):
    trees=stripped(d,b,t)
    if not trees: return 0
    l,u=2*A,7*A
    while u-l>1:
        x=(l+u)//2
        if all(pivot(T,x)[0] for T in trees): u=x
        else: l=x
    return u

@lru_cache(None)
def bounds(h,d,s,level):
    l,u=coarse(h,d,s)
    for t in range(1,min(level,s)+1):
        u=min(u,stripped_upper(d,h-d-1,t))
    return l,u

@lru_cache(None)
def pathceil(d,x):
    u,v=0,1
    for _ in range(d): u,v=v,x*v-A*A*u
    return cd(v,A**(d-1)) if d else A

def screen(n,U,allowed=None,level=0):
    assert U*A<Q
    step=A//B
    st=defaultdict(list)
    if allowed is None:
        allowed=((h,d,s) for h in range(6,n-5) for d in range(h) for s in range(h-d))
    for h,d,s in allowed:
        lb,ub=bounds(h,d,s,level)
        if ub<=2*A or ub<lb: continue
        end=min(ub,sr((min(h,n-h)-1)*A*A)+1)//step
        for j in range(max(2*B,(lb-1)//step-1),end+1):
            L=max(j*step,lb)
            H=(j+1)*step+1
            if L>H or ub<j*step: continue
            hub=W*L*(L-A)//(2*A*((h-1)*A-L))
            e=L*L-A*phi(s)
            if e>0:
                hub=max(hub,W*e*e//(2*e*e+2*(s+(d>=2))*A**4))
            p=pathceil(d,min(H,ub))
            mass=hub*A*A//(p*p)
            R=V*A//H+V*mass*L*L*Q//(W*H*H*U)
            if R*A<V*H: st[h,j].append(((h,d,s),R,lb,ub))
    pairs=set()
    for (h,j),ls in list(st.items()):
        h2=n-h
        if h2<h: continue
        for k,r,l,u in ls:
            for k2,r2,l2,u2 in st.get((h2,j),()):
                if h==h2 and k2<k: continue
                if max(l-u2,l2-u)*Q>=U*A: continue
                if r*r2<V*V: pairs.add((k,k2))
    return pairs

def resolvent(load,a):
    # Root is last spine vertex. Return the exact diagonal resolvent at a/Q.
    u,v=0,1
    for s in load:
        u,v=v,(a*a-s*Q*Q)*v-a*a*Q*Q*u
    return a*Q*u,v

for n in range(35,42):
    gs=[gap((k,)+(0,)*(n-2*k-2)+(k,)) for k in range((n-2)//2+1)]
    G,U=gs[7]
    assert U<min(l for k,(l,u) in enumerate(gs) if k!=7)
    pairs=screen(n,U)
    counts=[len(pairs)]
    for level in (2,3):
        if not any(x[2]+y[2] for x,y in pairs): break
        allowed={t for p in pairs for t in p}
        nxt=screen(n,U,allowed,level)
        assert nxt<=pairs
        pairs=nxt
        counts.append(len(pairs))
    print("ORDER",n,"2^64 G bracket",(G,U),"bucket pair counts",counts,flush=True)
    stats=Counter()
    for p in sorted(pairs):
        (h,d,s),(hh,dd,ss)=p
        if s or ss:
            print("  REQUIRES MEMBER GENERATION",p,flush=True)
            continue
        b,bb=h-d-1,hh-dd-1
        H,J=(b,)+(0,)*d,(bb,)+(0,)*dd
        l1,u1=root(H,1)
        l2,u2=root(J,1)
        X=min(u1,u2)+U
        if X<=max(l1,l2):
            how="radius reject"
        elif X>max(u1,u2):
            v1,w1=resolvent(H,X)
            v2,w2=resolvent(J,X)
            assert min(v1,v2,w1,w2)>0
            how="product reject" if v1*v2>=w1*w2 else "product survives"
        else:
            how="needs ranked roots"
        joined=H+J[::-1]
        a,z=gap(joined)
        beta=root(joined,2)
        rel="strict loss" if a>U else ("winning comet" if b==bb==7 else
              ("STRICT WIN" if z<G else "unresolved comparison"))
        nodal="strict nodal" if beta[1]<min(l1,l2) else (
              "not strict nodal" if beta[0]>min(u1,u2) else "boundary unresolved")
        stats[how,rel]+=1
        print("  brooms (hub leaves,handle edges)",(b,d),(bb,dd),how,rel,nodal,
              "2^64 gap",(a,z),flush=True)
        if rel=="STRICT WIN":
            print("  all comet gap brackets indexed by k:",gs,flush=True)
    print("  totals",dict(stats),flush=True)
```
