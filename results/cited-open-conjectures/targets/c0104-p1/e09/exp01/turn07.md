```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, prod

# Certify whole infinite gap chambers, not just individual J. A token J
# precedes an equal threshold H. Equal H's form one token of multiplicity m.
# Every consecutive token difference is its minimum plus an independent gap.
def chambers(r, L):
    def compositions(s):
        if not s:
            yield ()
        for t in range(1, s+1):
            for rest in compositions(s-t):
                yield (t,)+rest
    for mult in compositions(L):
        for js in combinations(range(r+len(mult)), r):
            it = iter(mult)
            yield tuple(0 if i in js else next(it) for i in range(r+len(mult)))

def add(a, b, scale=1):
    for k,v in b.items():
        a[k] = a.get(k,0) + scale*v

# Dictionary keys encode exponents in radix 16 (total degree <= 9).
def linear(a, c, variables):
    out = {k:c*v for k,v in a.items()} if c else {}
    for z in variables:
        for k,v in a.items():
            n=k+z
            out[n]=out.get(n,0)+v
    return out

@cache
def chamber(T):
    J = tuple(i for i,t in enumerate(T) if t==0)
    r=len(J)
    D=comb(r,2)
    L=sum(T)
    q=3-L
    z=[0]
    for i in range(len(T)-1):
        z.append(z[-1]+int(not (T[i]==0 and T[i+1]>0)))
    def diff(s,t):
        return z[t]-z[s], tuple(1<<(4*i) for i in range(s,t))
    pairs=[(u,v,*diff(J[u],J[v])) for u,v in combinations(range(r),2)]
    @cache
    def weight(k):
        a=[{0:comb(D,i)} if i<=D else {} for i in range(q+1)]
        for u,v,c,g in pairs:
            d=k[v]-k[u]
            a1=[linear(p,c+d,g) for p in a]
            if d:
                for i in range(1,q+1):
                    add(a1[i],a[i-1],-d)
            a=a1
        w=a[-1]
        if L==1:
            for n,sign in ((2,1),(1,-1)):
                b={0:1}
                for u,v,c,g in pairs:
                    b=linear(b,c+n*(k[v]-k[u]),g)
                add(w,b,sign)
        return w

    levels=tuple(h for h in reversed(range(len(T))) if T[h])
    out={}
    def rec(t,k,factors,sign):
        if t==len(levels):
            p=weight(k)
            for c,g in factors:
                p=linear(p,c,g)
            add(out,p,sign)
            return
        h=levels[t]
        for C in combinations((i for i,j in enumerate(J) if j>h),T[h]):
            def alloc(a,kk,fs,sg):
                if a==len(C):
                    rec(t+1,kk,fs,sg)
                    return
                i=C[a]
                c,g=diff(h,J[i])
                new=list(kk)
                new[i]+=1
                alloc(a+1,tuple(new),fs+((c+kk[i],g),),sg)
                if kk[i]:
                    alloc(a+1,kk,fs,-kk[i]*sg)
            alloc(0,k,factors,sign)
    rec(0,(0,)*r,(),1)
    return {k:v for k,v in out.items() if v}

@cache
def newton_row(n):
    if n==0: return (1,)
    p=newton_row(n-1)
    return tuple(k*((p[k] if k<len(p) else 0)+(p[k-1] if k else 0))
                 for k in range(n+1))

def newton(p,dim):
    for i in range(dim):
        q={}
        for key,c in p.items():
            n=(key>>(4*i))&15
            base=key-(n<<(4*i))
            for k,t in enumerate(newton_row(n)):
                if t:
                    v=base+(k<<(4*i))
                    q[v]=q.get(v,0)+c*t
        p={k:v for k,v in q.items() if v}
    return p

def evaluate(p,g):
    return sum(c*prod(t**((k>>(4*i))&15) for i,t in enumerate(g)) for k,c in p.items())

def scalar(J,H):
    vals=sorted(set(J)|set(H))
    T=[]
    Z=[]
    for v in vals:
        if v in J:
            T.append(0)
            Z.append(v)
        if v in H:
            T.append(H.count(v))
            Z.append(v)
    g=[Z[i+1]-Z[i]-int(not(T[i]==0 and T[i+1]>0)) for i in range(len(T)-1)]
    assert all(v>=0 for v in g)
    return evaluate(chamber(tuple(T)),g)

def verify(J):
    r=len(J)
    S=sum(J)+comb(r,2)
    terms=[]
    for L in range(4):
        for H in combinations_with_replacement(range(1,max(J)),L):
            if all(H.count(h)<=sum(j>h for j in J) for h in H):
                terms.append((H,scalar(J,H)))
    for x in range(S+1):
        A=prod(x+h for j in J for h in range(j))
        val=sum(c*(A//prod(x+h for h in H)) for H,c in terms)
        @cache
        def P(n):
            p=[x if n else 1,0,0,0]
            for h in range(1,n):
                p=[(x+h)*v+((n-h)*p[i-1] if i else 0) for i,v in enumerate(p)]
            return p
        @cache
        def det(C):
            if not C: return (1,0,0,0)
            i=len(C)-1
            a=[0]*4
            for t,j in enumerate(C):
                p,d=P(i+j),det(C[:t]+C[t+1:])
                for k in range(4):
                    a[k]+=(-1)**(t+i)*sum(p[v]*d[k-v] for v in range(k+1))
            return a
        assert val==det(J)[3], (J,x,val,det(J)[3])
for J in ((1,2,3),(0,3,4),(1,2,4,7),(2,3,5,8)):
    verify(J)
print("Chamber reconstruction versus (8.1): exact polynomial equality on four control minors.")

for r in range(1,5):
    for L in range(4):
        cnt=Counter()
        first=None
        for T in chambers(r,L):
            p=chamber(T)
            cnt["chambers"]+=1
            cnt["positive monomials"]+=sum(c>0 for c in p.values())
            if not p:
                cnt["identically zero"]+=1
            elif min(p.values())>0:
                cnt["ordinary certified"]+=1
            else:
                N=newton(p,len(T)-1)
                if all(c>=0 for c in N.values()):
                    cnt["Newton certified"]+=1
                else:
                    cnt["unresolved"]+=1
                    if first is None:
                        k,c=next((k,c) for k,c in N.items() if c<0)
                        first=(T,tuple((k>>(4*i))&15 for i in range(len(T)-1)),c)
        print("r,L",r,L,dict(cnt),"first adverse Newton coordinate",first,flush=True)
```
