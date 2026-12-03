```python
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate
from math import comb
from operator import mul
from random import Random
from time import monotonic

# Break the gap condition from turn 4: require lambda_3 > mu_1.
# Hold d=(lambda_3,...) and a=mu fixed; grow BOTH top rows.
# m=1+max(d_1,a_1), lambda(k)=(m+k,m+k-1,d), k>=1.
# The cuts with c_1<m are exactly the cuts at k=1. Every other
# nonzero cut is (m+i-1,d), 1<=i<k: otherwise the right factor
# disconnects between its first and second rows. Keep these cuts
# individually; in particular, do not assume hockey-stick cancellation.

pts=((3,4),(7,8),(1,4),(1,8))
rng=Random(710196)
N0=82
start=monotonic()
stop=start+219

class Budget(Exception):
    pass

def connected(L,a):
    A=a+(0,)*(len(L)-len(a))
    if len(A)!=len(L) or L[0]<=A[0]:
        return False
    ended=False
    for i,(l,v) in enumerate(zip(L,A)):
        if l<v or (l>v and (ended or (i and l<A[i-1]))):
            return False
        ended |= l==v
    return True

def cuts(w,a,d):
    n=max(len(a),len(d)+1)
    A=a+(0,)*(n+2-len(a))
    B=d+(0,)*(n+2-len(d))
    def walk(i,c,prev,left_end,right_end):
        if i==n:
            yield c
            return
        lo=A[i+1]
        hi=min(max(0,prev-1),B[i-1] if i else w-2)
        if left_end:
            hi=min(hi,A[i+1])
        if i and (right_end or prev>B[i-1]):
            lo=max(lo,B[i-1])
        for v in range(lo,hi+1):
            if not A[i+1]<v<A[i]:
                yield from walk(i+1,c+(v,) if v else c,v,
                                left_end or v==A[i+1],
                                right_end or (i>0 and v==B[i-1]))
    yield from walk(0,(),w-1,False,False)

@lru_cache(None)
def mono(e,h):
    return tuple((-1)**h*comb(u+e+1,e+h+1) for u in range(N0+1))

@lru_cache(12000)
def prefix(w,a,b):
    if monotonic()>jobstop:
        raise Budget
    L=(w,)+b
    if len(L)-len(a)<=1:
        r=len(L)
        while r>1 and len(a)>=r and L[r-1]==a[r-1]:
            r-=1
        e=w-(a[r-1] if len(a)>=r else 0)-r
        return mono(e,r-1)
    A=bool(a and a[0]==w-1)
    B=bool(b and b[0]==w-1)
    if A and not B:
        assert a[1:]==b
        return mono(0,0)
    if A:
        V=prefix(w-1,a[1:],b[1:])
        return tuple(accumulate((0,)+tuple(-v for v in V[:-1])))
    if not B:
        return tuple(accumulate(prefix(w-1,a,b)))
    pairs=Counter()
    for c in cuts(w,a,b[1:]):
        pairs[prefix(w-1,a,c),prefix(w-1,c,b[1:])]+=1
    row=[0]*(N0+1)
    for (U,V),n in pairs.items():
        for i,(p,q) in enumerate(zip(U[1:],V),1):
            row[i]-=p*q*n
    return tuple(accumulate(row))

def newton(v):
    h=[]
    while v:
        h.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    while h and not h[-1]:
        h.pop()
    return tuple(h)

def extend(v,n):
    if n<len(v):
        return list(v[:n+1])
    h=list(newton(v))
    out=[]
    for _ in range(n+1):
        out.append(h[0])
        for j in range(len(h)-1):
            h[j]+=h[j+1]
    return out

@lru_cache(1000)
def ker(D,p,q):
    c=(q-p)**(D+1)
    v=[(q**(D+1)-c)//p]
    for i in range(1,D+1):
        b=(-1)**(i+1)*comb(D+1,i)*c-(q-p)*v[-1]
        z,r=divmod(b,p)
        assert not r
        v.append(z)
    return tuple(v)

def bern(h):
    B=[h[0]]
    for j in range(1,len(h)):
        B=[x+y for x,y in zip(B+[0],[0]+B)]
        B[0]+=(-1)**j*h[j]
    return tuple(B)

def ladder(d,a,K,selected,check=False):
    m=max(d[0],a[0])+1
    L0=(m+1,m)+d
    D0=sum(L0)-sum(a)-1
    assert D0<=N0 and connected(L0,a)
    N=D0+2*(K-1)
    low=list(cuts(m+1,a,d))
    if len(low)>360:
        raise Budget
    pairs=Counter((prefix(m,a,c),prefix(m,c,d)) for c in low)
    fixed=[(extend(U,N),[0]+extend(V,N)[:-1],n) for (U,V),n in pairs.items()]
    history=[]
    R=[None,list(range(N+1))]
    for r in range(2,K):
        R.append(list(accumulate(R[-1])))
    for k in range(1,K+1):
        if monotonic()>jobstop:
            raise Budget
        w=m+k
        D=D0+2*(k-1)
        if check:
            allcuts=set(cuts(w,a,d))
            expected=set(low)|{(m+i-1,)+d for i in range(1,k)}
            assert allcuts==expected,(w,a,d)
        if k>1:
            fixed=[(list(accumulate(U)),list(accumulate(V)),n) for U,V,n in fixed]
            history=[list(accumulate(F)) for F in history]
        F=[0]*(N+1)
        score=k in selected
        if score:
            W=[ker(D,p,q) for p,q in pts]
            norm=[0]*4
            minus=[0]*4
            signed=[0]*4
        def add(U,V,n):
            row=[-v for v in map(mul,U,V)]
            for j,v in enumerate(row):
                F[j]+=n*v
            if score:
                for t,h in enumerate(W):
                    s=sum(map(mul,row,h))*n
                    signed[t]+=s
                    norm[t]+=abs(s)
                    minus[t]+=n*(s<0)
        for U,V,n in fixed:
            add(U,V,n)
        for i,U in enumerate(history,1):
            add(U,R[k-i],1)
        history.append(F)
        if check:
            base=prefix(w,a,(w-1,)+d)
            assert list(accumulate(F))[:min(N,N0)+1]==list(base[:min(N,N0)+1])
        if score:
            h=newton(F[:D+1])
            B=bern(h)
            rec=[]
            for j,(p,q) in enumerate(pts):
                s=sum(b*(p-q)**i*q**(D-i) for i,b in enumerate(h))
                assert s==signed[j] and norm[j]>0
                rec.append((Q(s,norm[j]),Q(s,q**D),minus[j]))
            yield (w,w-1)+d,a,rec,B,len(low),k-1

jobstop=stop
for a,d in (((4,2),(5,3,2,1)),((6,3),(8,5,4,2,1))):
    list(ladder(d,a,6,set(range(1,7)),True))
print("split regrouping agrees with literal full part recursion and exact cut sets on 12 overlapping shapes",flush=True)

initial=[
    ((9,7,5,3,1),(8,5,2)),
    ((11,8,6,3,2,1),(8,4,1)),
    ((13,10,7,5,3,1),(10,6,3)),
    ((7,5,4,3,2,1),(5,3)),
    ((12,11,9,7,6,4,3,1),(10,7,4,2)),
    ((10,8,7,5,3,2,1),(9,8,5,2)),
]
def mutate(d,a):
    if rng.randrange(3)==0:
        t=rng.randint(1,d[0]-1)
        i,j=rng.choice(((0,0),(1,0),(0,1),(1,1)))
        def exp(v,ins):
            return tuple(sorted([b+(b>=t) for b in v]+([t] if ins else []),reverse=True))
        return exp(d,i),exp(a,j)
    outer=rng.randrange(2)
    s=set(d if outer else a)
    if rng.randrange(4) and s:
        v=rng.choice(sorted(s))
        s.remove(v)
        if rng.randrange(5):
            b=v+rng.choice((-2,-1,1,2))
            if b>0:
                s.add(b)
    else:
        s.add(rng.randint(1,d[0]+1))
    v=tuple(sorted(s,reverse=True))
    return (v,a) if outer else (d,v)

seen=set()
beam=[[] for _ in pts]
best=[None]*4
done=Counter()
widths=Counter()
bsigns=Counter()
complete=partial=skipped=0
neg=None
for step in range(1300):
    if monotonic()>stop-1 or sum(done.values())>=2400:
        break
    if step<len(initial):
        d,a=initial[step]
    else:
        j=step%4
        parent=rng.choice(beam[j])[1:] if beam[j] and step%6 else rng.choice(initial)
        d,a=mutate(*parent)
    if (d,a) in seen or not d or not a or not 1<=d[0]-a[0]<=6 or d[0]>21:
        continue
    L=(d[0]+2,d[0]+1)+d
    D0=sum(L)-sum(a)-1
    if not 3<=len(L)-len(a)<=7 or D0>N0 or not connected(L,a):
        continue
    seen.add((d,a))
    K=96 if step in (0,3) else rng.choice((20,24,28,32,40,48,64))
    selected={k for k in (1,2,3,4,6,8,12,16,20,24,28,32,40,48,64,80,96,K)
              if k<=K and k+d[0]+1>=15}
    jobstop=min(stop,monotonic()+(29 if K>=80 else 7))
    n=0
    local=[None]*4
    try:
        for L,a,rec,B,nlow,nhigh in ladder(d,a,K,selected):
            n+=1
            done[nhigh+1]+=1
            widths[L[0]]+=1
            bsigns["nonnegative" if min(B)>=0 else "mixed"]+=1
            for j,(r,H,minus) in enumerate(rec):
                item=(r,L,a)
                if local[j] is None or r<local[j]:
                    local[j]=r
                if best[j] is None or item<best[j][0]:
                    best[j]=(item,H,minus,nlow,nhigh,B)
                if H<0:
                    neg=(L,a,pts[j],H,B)
            if neg:
                break
        complete+=1
    except Budget:
        if n:
            partial+=1
        else:
            skipped+=1
    if neg:
        break
    for j,r in enumerate(local):
        if r is not None:
            beam[j].append((r,d,a))
            beam[j].sort()
            del beam[j][16:]
print("all with lambda_3 > mu_1; full/partial/skipped ladders",complete,partial,skipped)
print("scored",sum(done.values()),"width range",(min(widths),max(widths)),
      "Bernstein signs",dict(bsigns),"by growth k",sorted(done.items()))
for pt,v in zip(pts,best):
    if v:
        (r,L,a),H,n,base,extra,B=v
        print("x",Q(*pt),"minimum ratio",r,"L",L,"mu",a,"H",H,
              "negative terms",n,"of",base+extra,"compact cuts",base,
              "degree",len(B)-1,"B",[(i,b) for i,b in enumerate(B) if b])
print("negative full density",neg,flush=True)
```
