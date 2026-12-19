```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, comb
from pysat.solvers import Minicard

# Self-contained: no files from an earlier run are needed.
def square(x):
    z = F(x)
    return z >= 0 and isqrt(z.numerator)**2 == z.numerator and isqrt(z.denominator)**2 == z.denominator

def add(P,Q,A,B):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,h=Q
    if x==z and y==-h: return None
    m=F(3*x*x+2*(A+B)*x+A*B,2*y) if x==z else F(h-y,z-x)
    t=m*m-A-B-x-z
    return (t,m*(x-t)-y)

def torsion(A,B,P):
    S={None,(0,0),(-A,0),(-B,0)}
    def adjoin(R):
        old=tuple(S); T=R
        while T not in S:
            S.update(add(U,T,A,B) for U in old)
            T=add(T,R,A,B)
    adjoin(P)
    if len(S)==8:
        for R in tuple(S):
            if R is None or R[1]==0: continue
            x,y=R
            ds=[F(x),F(x+A),F(x+B)]
            if not all(map(square,ds)): continue
            r,s,t=[F(isqrt(z.numerator),isqrt(z.denominator)) for z in ds]
            if r*s*t!=-y: r=-r
            h=r*s+s*t+t*r
            U=(x+h,-y-(r+s+t)*h)
            assert add(U,U,A,B)==R
            adjoin(U)
            break
    assert len(S) in (8,12,16)
    return S

@lru_cache(None)
def primes(n):
    ans=[]; p=2
    while p*p<=n:
        if n%p==0:
            ans.append(p)
            while n%p==0: n//=p
        p+=1
    if n>1: ans.append(n)
    return tuple(ans)

def insert(b,z):
    while z:
        j=z.bit_length()-1
        if j not in b:
            b[j]=z
            return
        z^=b[j]

@lru_cache(None)
def descent(A,B):
    gens=[(-1,-1)]+[(p,1) for p in primes(A*B)]+[(1,p) for p in primes(A*(B-A))]
    cons={}; missed=[]
    for p in sorted({2,*primes(A*B*(B-A))}):
        k=3 if p==2 else 2
        @lru_cache(None)
        def C(n):
            assert n
            v=0
            while n%p==0: n//=p; v^=1
            return v | ((n%8//2)<<1) if p==2 else v | (2*int(pow(n%p,(p-1)//2,p)!=1))
        e=(0,-A,-B); lb={}
        for j,r in enumerate(e):
            ds=[r-f for f in e]
            ds[j]=ds[(j+1)%3]*ds[(j+2)%3]
            insert(lb,C(ds[0])|(C(ds[1])<<k))
        def sample(n,den):
            ds=[n-den*f for f in e]
            if 0 not in ds:
                a,b,c=map(C,ds)
                if a^b^c==0: insert(lb,a|(b<<k))
        if p==2:
            for n in range(1,32,2): sample(n,4)
        scale=1
        for j in range((A*B*(B-A)).bit_length()+5):
            if len(lb)==k: break
            for r in e:
                for h in (range(1,16,2) if p==2 else range(1,p)):
                    sample(r+scale*h,1)
                    if len(lb)==k: break
                if len(lb)==k: break
            scale*=p
        if len(lb)<k:
            missed.append(p)
            continue
        assert len(lb)==k
        col=[C(a)|(C(b)<<k) for a,b in gens]
        for t in range(1,1<<(2*k)):
            if all((t&v).bit_count()%2==0 for v in lb.values()):
                insert(cons,sum(((t&v).bit_count()%2)<<j for j,v in enumerate(col)))
    d=len(gens)-len(cons)-2
    assert d>=0
    return d,tuple(missed)

def extra_point(A,B,S):
    tx={R[0] for R in S if R is not None}
    for den in (1,2,3,4,5):
        a,b=A*den**2,B*den**2
        for seq in (range(-b+1,-a),range(1,max(1500,3*b)+1)):
            for n in seq:
                y2=n*(n+a)*(n+b)
                y=isqrt(y2)
                if y*y==y2 and F(n,den**2) not in tx:
                    return (F(n,den**2),F(y,den**3))
    return None

@lru_cache(None)
def classify(u,v,w):
    A,B=u*(w-v),v*(w-u)
    P=(u*v,u*v*w)
    # x(2P)=(u+v-w)^2/4. Mazur with full 2-torsion: if P
    # is torsion, then 2P has order 2, 3 or 4.
    U=(u+v-w)**2
    if U:
        h=U*U-16*A*B
        if h and h*h!=4*U*U*(U+4*A)*(U+4*B):
            return ('P',)
    S=torsion(A,B,P)
    d,miss=descent(A,B)
    if d:
        R=extra_point(A,B,S)
        if R is not None: return ('W',R,d)
        return ('U',d,miss)
    slopes=set()
    for R in S:
        if R is None: continue
        t=F(R[0]-u*v,u*v*w)
        if t and all(square(1+n*t) for n in (u,v,w)): slopes.add(t)
    zero=all(square(F(n,u)) for n in (v,w))
    return ('Z',len(S),tuple(sorted(slopes)),zero)

def canonical(I):
    i,j,k,l=I
    g=gcd(j-i,gcd(k-i,l-i))
    return ((j-i)//g,(k-i)//g,(l-i)//g),g,i

forbid=[]; unknown=[]; wins=[]; largest=0
pc=Counter(); ac=Counter(); nontrivial=[]; symcodes=[]
for w in range(3,57):
    for u,v in combinations(range(1,w),2):
        if gcd(w,gcd(u,v))!=1: continue
        z=classify(u,v,w); tag=z[0]; pc[tag]+=1
        if w==u+v: symcodes.append(tag)
        elif tag!='P': nontrivial.append(((u,v,w),tag))
        for g in range(1,56//w+1):
            count=57-g*w
            ac[tag]+=count
            if tag not in ('U','Z'): continue
            for i in range(count):
                I=(i,i+g*u,i+g*v,i+g*w)
                if tag=='U':
                    unknown.append(I)
                    continue
                actual=[]
                for t in z[2]:
                    H=tuple(n for n in range(57) if square(1+F(n-i,g)*t))
                    assert set(I)<=set(H)
                    actual.append((t,H))
                if z[3]:
                    H=tuple(n for n in range(57) if square(F(n-i,g*u)))
                    assert set(I)<=set(H)
                    actual.append((None,H))
                largest=max([largest]+[len(H) for t,H in actual])
                good=[(t,H) for t,H in actual if len(H)>=13]
                if good: wins.append((I,good))
                else: forbid.append(I)
assert sum(ac.values())==comb(57,4)
print("tags P=base point infinite, W=explicit other nontorsion, U=unresolved, Z=rank zero")
print("primitive",dict(pc),"actual",dict(ac),"max actual rank-zero hits",largest,"wins",wins,flush=True)
print("forced N=53:",classify(1,51,52))
print("symmetric primitive tags by (w,u):",''.join(symcodes))
print("exceptional nonsymmetric primitive tags:",nontrivial,flush=True)

def cap(k):
    if k<=3: return k
    if k==4: return 3
    if k==5: return 4
    return sum(isqrt(1+24*n)**2==1+24*n for n in range(k))

def make(N,ban_unknown):
    s=Minicard()
    for I in forbid+(unknown if ban_unknown else []):
        if I[-1]<N: s.add_clause([-(n+1) for n in I])
    s.add_atmost(list(range(1,N+1)),13)
    s.add_atmost(list(range(-N,0)),N-13)
    for step in range(1,(N-1)//3+1):
        for r in range(step):
            seq=list(range(r+1,N+1,step)); mx=min(52,len(seq))
            for k in range(4,mx+1):
                if k<mx and cap(k+1)==cap(k): continue
                b=cap(k)
                for j in range(len(seq)-k+1):
                    s.add_atmost(seq[j:j+k],b)
    m=N-51
    for part in (list(range(1,m+1)),list(range(52,N+1))):
        s.add_atmost([-x for x in part],len(part)-2)
    return s

def probe(s,N,budget):
    s.conf_budget(budget)
    st=s.solve_limited()
    if st is not True: return st
    H=tuple(x-1 for x in s.get_model() if 1<=x<=N)
    assert len(H)==13
    tags=Counter(classify(*canonical(I)[0])[0] for I in combinations(H,4))
    assert not tags['Z']
    return H,dict(tags)

for N in (53,57,54,55,56):
    for ban_unknown in (False,True):
        s=make(N,ban_unknown)
        print("N",N,"also ban unresolved",ban_unknown,"result",probe(s,N,10000),flush=True)
        s.delete()
```
