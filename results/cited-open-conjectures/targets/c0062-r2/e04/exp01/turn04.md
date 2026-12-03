```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, combinations
from math import comb, factorial, gcd
from struct import iter_unpack
from time import monotonic

@cache
def parts(n,w):
    if not n: return ((),)
    return tuple((i,)+u for i in range(min(n,w),0,-1) for u in parts(n-i,i))

@cache
def hooks(p):
    return Counter((w-j,1+sum(v>=j for v in p[i+1:]))
                   for i,w in enumerate(p) for j in range(1,w+1))

def star(p,w,N):
    return tuple(w-v for v in reversed(p+(0,)*(N-len(p))) if v!=w)

def hard(n):
    for L in parts(n,n):
        for M in parts(n,n):
            if any(x<y for x,y in zip(accumulate(L),accumulate(M))): continue
            S,T=(star(p,L[0],len(M)) for p in (L,M))
            if sum(S)>12 and hooks(L)-hooks(S): yield L,M,S,T

BITS=160
BASE=1<<BITS

@cache
def choices(mask,r):
    return tuple(sum(u) for u in combinations(
        (1<<j for j in range(mask.bit_length()) if mask>>j&1),r))

def hhl(L):
    n=sum(L); F=(1<<n)-1; Q=sum(comb(w,2) for w in L)
    B=sum(i*w for i,w in enumerate(L)); bias=sum(comb(w,2) for w in L[1:])
    cells=[(i,j) for i in reversed(range(len(L))) for j in range(L[i])]
    shifts=[]
    for i,j in cells:
        att=sum(1<<s for s,(u,v) in enumerate(cells)
                if (u==i and v>j) or (u==i-1 and v<j))
        down=(1<<cells.index((i-1,j))) if i else 0
        extra=L[i]-1-j+(1+sum(w>j for w in L[i+1:]))*(Q+1)
        shifts.append([32*((att&R).bit_count()+(extra if i and not down&R else 0))
                       for R in range(F+1)])
    @cache
    def V(mask,g):
        if not mask: return 1
        ans=0
        for U in choices(mask,g[0]):
            R=mask^U; shift=0; v=U
            while v:
                bit=v&-v; v-=bit; shift+=shifts[bit.bit_length()-1][R]
            ans+=V(R,g[1:])<<shift
        return ans
    out={}
    for g in parts(n,n):
        x=V(F,g)
        assert not x% (1<<(32*bias))
        raw=(x>>(32*bias)).to_bytes(4*(Q+1)*(B+1),'little')
        cols=[0]*(Q+1); mass=0
        for j,(c,) in enumerate(iter_unpack('<I',raw)):
            if c:
                b,a=divmod(j,Q+1); cols[a]+=c<<(BITS*b); mass+=c
        expected=factorial(n)
        for v in g: expected//=factorial(v)
        assert mass==expected
        out[g]=cols
    V.cache_clear()
    return out

@cache
def eh(r):
    if not r: return {():1}
    ans=Counter()
    for i in range(1,r+1):
        for g,v in eh(r-i).items():
            ans[tuple(sorted(g+(i,),reverse=True))]+=(-1)**(i-1)*v
    return dict(ans)

@cache
def gb(n,r):
    if r in (0,n): return 1
    return gb(n-1,r-1)+(gb(n-1,r)<<(BITS*r))

@cache
def Ph(M):
    if not M: return {():1}
    r=len(M); n=sum(M); nu=tuple(w-1 for w in M if w>1); out=Counter()
    for g,a in Ph(nu).items():
        for h,b in eh(r).items():
            out[tuple(sorted(g+h,reverse=True))]+=a*b
    for eta in parts(n,n):
        if eta==M or len(eta)<len(nu): continue
        if not all(x-(nu[i] if i<len(nu) else 0) in (0,1)
                   for i,x in enumerate(eta)): continue
        c=1
        for j,mult in Counter(eta).items():
            d=sum(x>=j for x in eta)-sum(x>=j for x in nu)
            c*=gb(mult,d)
        for g,v in Ph(eta).items(): out[g]-=c*v
    return {g:x for g,x in out.items() if x}

def source(L,M,H):
    n=sum(L)
    assert len(parts(n,n))*factorial(n)**3*16**n<BASE//2
    b=1
    for mult in Counter(M).values():
        for j in range(1,mult+1): b*=1-(1<<(BITS*j))
    h=Ph(M); A={}
    for a in range(len(next(iter(H.values())))):
        x=b*sum(v*H[g][a] for g,v in h.items()); j=0
        while x:
            z=(x+BASE//2)%BASE-BASE//2
            if z: A[a,j]=z
            x=(x-z)>>BITS; j+=1
    assert {j:v for (a,j),v in A.items() if not a}==(
        {j:v for (a,j),v in hookprod(hooks(L)).items() if not a} if L==M else {})
    if L==M: assert A==hookprod(hooks(L))
    return A

def times(A,h):
    a,b=h; D=Counter(A)
    for (i,j),v in A.items(): D[i+a,j+b]-=v
    return {u:v for u,v in D.items() if v}

def hookprod(hs):
    A={(0,0):1}
    for h in hs.elements(): A=times(A,h)
    return A

def divide(A,h):
    a,b=h; lines=defaultdict(dict)
    for (i,j),v in A.items():
        s=j//b if b else i//a
        lines[i-s*a,j-s*b][s]=v
    if any(sum(row.values()) for row in lines.values()): return None
    D={}
    for (i,j),row in lines.items():
        v=0
        for s in range(min(row),max(row)):
            v+=row.get(s,0)
            if v: D[i+s*a,j+s*b]=v
    assert times(D,h)==A
    return D

def core(A,L,S):
    num=list((hooks(S)-hooks(L)).elements())
    den=list((hooks(L)-hooks(S)).elements())
    r=sum(L)
    for h in den:
        C=divide(A,h)
        while C is None:
            v=next(v for v in num if v[0]*h[1]==v[1]*h[0])
            num.remove(v); A=times(A,v); r+=1; C=divide(A,h)
        A=C; r-=1
    assert r+len(num)==sum(S)
    return A,r,num

def strip(A,r):
    factors=[]
    candidates=set((a,b) for a,b in A if a+b and a<=12 and b<=12)
    candidates.update((a,b) for a in range(13) for b in range(13) if a+b)
    for h in sorted(candidates,key=lambda u:(-sum(u),u)):
        while r:
            D=divide(A,h)
            if D is None: break
            A=D; r-=1; factors.append(h)
    return A,r,factors

def differences(v):
    while v:
        yield v[0]
        v=[b-a for a,b in zip(v,v[1:])]

def cert(A,r):
    Q=max(a for a,b in A); B=max(b for a,b in A)
    if r==0 and min(A.values())>=0: return ('bivariate',1,0,0)
    order=max(0,r-1)
    memo={}
    for k in range(1,B+4+order):
        v=[0]*(k*Q+B+1)
        for (a,b),c in A.items(): v[k*a+b]+=c
        for _ in range(r): v=list(accumulate(v))
        if r and any(v[-r:]): raise ArithmeticError(('not divisible',k,r))
        if min(v)<0: return ('failed',k,v.index(min(v)),min(v))
        if k>=B+1: memo[k]=v
    if not r: return ('separated',B+3,0,0)
    bands=gaps=0
    for i in range(Q+1):
        for s in range(B+1):
            f=[memo[k][k*i+s] for k in range(B+3,B+4+order)]
            if min(differences(f))<0: return ('band inconclusive',i,s,0)
            bands+=1
        if i==Q: break
        table=[]
        for u in range(order+1):
            f=[]
            for v in range(order+1-u):
                k=B+1+u+v
                f.append(memo[k][k*i+B+u])
            table.append(list(differences(f)))
        for h in range(order+1):
            if min(differences([row[h] for row in table[:order+1-h]]))<0:
                return ('gap inconclusive',i,h,0)
        gaps+=1
    # The last q-layer has a band but no gap before a subsequent layer.
    for s in range(B+1):
        f=[memo[k][k*Q+s] for k in range(B+3,B+4+order)]
        if min(differences(f))<0: return ('band inconclusive',Q,s,0)
        bands+=1
    return ('Newton',B+3+order,bands,gaps)

def solve(n):
    start=monotonic(); groups=defaultdict(list)
    for L,M,S,T in hard(n): groups[L].append((M,S,T))
    stats=Counter(); trials=Counter(); counts=Counter()
    for ix,(L,rows) in enumerate(groups.items()):
        H=hhl(L)
        for M,S,T in rows:
            A=source(L,M,H); C,r,extra=core(A,L,S)
            D,p,removed=strip(C,r)
            assert len(removed)+len(extra)+p==sum(S)
            for step in range(1+len(removed)+len(extra)):
                z=cert(D,p)
                if z[0] in ('bivariate','separated','Newton'):
                    stats[z[0]]+=1; counts['finite']+=z[1] if z[0]!='bivariate' else 0
                    counts['bands']+=z[2]; counts['gaps']+=z[3]
                    trials[step]+=1
                    break
                hs=removed[::-1]+sorted(extra,key=lambda u:(sum(u),u))
                if step==len(hs):
                    print('UNRESOLVED',L,M,S,T,p,z,flush=True)
                    stats['unresolved']+=1
                    break
                D=times(D,hs[step]); p+=1
        if n==12 and (ix+1)%5==0:
            print('size 12 checkpoint',ix+1,len(groups),dict(stats),
                  round(monotonic()-start,1),flush=True)
    print('RESULT source size',n,'groups',len(groups),'certificates',dict(stats),
          'factors restored histogram',dict(trials),'checks',dict(counts),
          'seconds',round(monotonic()-start,2),flush=True)

for n in (9,10,11,12): solve(n)
```
