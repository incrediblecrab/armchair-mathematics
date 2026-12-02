```python
from functools import cache
from itertools import combinations
from math import comb, factorial, gcd, isqrt, prod
from fractions import Fraction

# Resolve the two rank-7 scores left open by the pair-price bound.
# Optimize both rational endpoints of the reduced (linear) score.
p, s = 9, 6
zero = (0,0,0,0)
def add(a,b,m=1):
    return tuple(x+m*y for x,y in zip(a,b))

@cache
def block(ds,delta):
    e = tuple(n-d-1 for n,d in zip(delta,ds))
    if min(e)<0:
        return zero
    total=zero
    for h in combinations(range(1,s+1),len(ds)):
        ways,used=factorial(p-sum(delta)),0
        for j,(pos,v) in enumerate(zip(h,e),1):
            slots=pos-j-used
            if slots<v:
                ways=0
                break
            ways*=comb(slots,v)*factorial(v)
            used+=v
        if not ways:
            continue
        layers=[1]*s
        for pos,d in zip(h,ds):
            layers[pos-1]+=d
        # Coefficients count assignments of internal ranks to unordered layers.
        # At prefix zero there is no restriction on the last internal minimum.
        D,A,n=[(1,0,0,0)],[zero],layers[0]
        for b in layers[1:]:
            n+=b
            left=zero
            tail=tuple(sum(v[i] for v in D+A) for i in range(4))
            nd,na=[],[]
            for j in range(1,n-b+2):
                c=comb(n-j,b-1)
                nd.append(tuple(c*v for v in tail))
                na.append((0,)+(tuple(c*v for v in left[:3])))
                if j<=len(D):
                    left=add(left,D[j-1])
                    tail=add(add(tail,D[j-1],-1),A[j-1],-1)
            D,A=nd,na
        C=tuple(sum(v[i] for v in D+A) for i in range(4))
        total=add(total,C,ways*prod(map(factorial,layers)))
    return total

def elem(w,k):
    return sum(map(prod,combinations(w,k)))

def line(w):
    n=sum(w)
    pairs=comb(p-n,2)
    c=add(zero,block((1,2),(p-n,n)),pairs*elem(w,3))
    for a in w:
        c=add(c,block((1,1,1),(p-n,n-a,a)),pairs*comb(n-a,2)*comb(a,2))
    return c

def generic(w):
    c=add(zero,block((3,),(p,)),elem(w,4))
    for i,a in enumerate(w):
        c=add(c,block((2,1),(p-a,a)),comb(a,2)*elem(w[:i]+w[i+1:],3))
    for u in combinations(w,2):
        c=add(c,line(u))
    return c

@cache
def correction(w):
    n=sum(w)
    c=add(line(w),block((3,),(p,)),-(elem(w,3)*(p-n)+elem(w,4)))
    for u in combinations(w,2):
        c=add(c,line(u),-1)
    for i,a in enumerate(w):
        other=w[:i]+w[i+1:]
        lost=elem(other,2)*(p-n)+elem(other,3)
        c=add(c,block((2,1),(p-a,a)),-comb(a,2)*lost)
    return c

Q=10**9
v=isqrt(126*Q*Q)
lo=(13*Q-v-1)//43
hi=(13*Q-v+42)//43
def P(a):
    return 43*a*a-26*a*Q+Q*Q
assert 0<lo<hi and P(lo)>0>P(hi)
print("first separator bracket",lo,hi,"over",Q,flush=True)

def score(c,a):
    # 1849*Q times the remainder of -Gamma(-z) at z=a/Q
    b0,b1,b2,b3=c
    return Q*(-1849*b0+43*b2-26*b3)+a*(1849*b1-1118*b2+633*b3)

def optimize(w,a):
    n=len(w)
    base=generic(w)
    pairs=list(combinations(range(n),2))
    pid={e:i for i,e in enumerate(pairs)}
    lines=[]
    for k in range(3,n):
        for L in combinations(range(n),k):
            ws=tuple(w[i] for i in L)
            if sum(ws)>p-2:
                continue
            c=correction(ws)
            loss=-score(c,a)
            if loss>0:
                lines.append((L,ws,sum(1<<pid[e] for e in combinations(L,2)),loss,c))
    # If there is any adverse line, distinguish one of maximum size.
    # Up to permutations of equally weighted points, one representative
    # per weight multiset is enough. Finish by exact weighted pair packing.
    reps={}
    for i,(_,ws,_,_,_) in enumerate(lines):
        reps.setdefault(ws,i)
    best,witness,states=0,(),0
    for ws,i in reps.items():
        L,_,mask,loss,_=lines[i]
        js=[j for j,(U,_,m,_,_) in enumerate(lines) if len(U)<=len(L) and not m&mask]
        inc=[0]*len(pairs)
        for k,j in enumerate(js):
            for e in combinations(lines[j][0],2):
                inc[pid[e]] |= 1<<k
        conflict=[0]*len(js)
        for k,j in enumerate(js):
            for e in combinations(lines[j][0],2):
                conflict[k] |= inc[pid[e]]
        @cache
        def opt(allowed):
            if not allowed:
                return 0,-1
            pivot=max((b&allowed for b in inc),key=int.bit_count)
            rem=allowed^pivot
            val,choice=opt(rem)[0],-1-pivot
            while pivot:
                t=pivot&-pivot
                k=t.bit_length()-1
                u=lines[js[k]][3]+opt(allowed & ~conflict[k])[0]
                if u>val:
                    val,choice=u,k
                pivot^=t
            return val,choice
        allowed=(1<<len(js))-1
        val=loss+opt(allowed)[0]
        states+=opt.cache_info().currsize
        if val>best:
            chosen=[i]
            while allowed:
                _,k=opt(allowed)
                if k<0:
                    allowed ^= -1-k
                else:
                    chosen.append(js[k])
                    allowed &= ~conflict[k]
            best,witness=val,tuple(chosen)
        opt.cache_clear()
    c=base
    fam=[]
    for i in witness:
        c=add(c,lines[i][4])
        fam.append(lines[i][0])
    assert score(c,a)==score(base,a)-best
    assert all(len(set(A)&set(B))<=1 for A,B in combinations(fam,2))
    return score(c,a),c,sorted(fam),states

for w in ((1,1,1,1,1,1,1,2),(1,1,1,1,1,2,2)):
    endpoints=[optimize(w,a) for a in (lo,hi)]
    for a,(value,c,lines,states) in zip((lo,hi),endpoints):
        print("weights",w,"endpoint",a,"minimum",Fraction(value,1849*Q),
              "prefix polynomial",c,"exceptional lines",lines,"DP states",states,flush=True)
    lb=min(v for v,*_ in endpoints)
    print("uniform strict lower bound for signed prefix divided by 9!:",
          Fraction(lb,1849*Q*factorial(9)),flush=True)
    if endpoints[0][1]==endpoints[1][1]:
        print("same minimizing polynomial at the exact separator",flush=True)
```
