```python
from itertools import combinations_with_replacement
from math import comb, gcd
from time import monotonic

# Same transportation hypothesis, now including columns for which the
# third cap actually cuts the (p,q) rectangle. Test entire dilation rays.
def packed_count(s, c, m, g):
    if not m:
        return 1
    n = s*m
    if g == 3:
        A,B,C = (m*z for z in c)
        cols = sum(max(0, min(B,n-u)-max(0,n-u-C)+1)
                   for u in range(min(n,A)+1))
        return cols**3
    if g == 0:
        cycles = [(x,1) for x in range(3) for _ in range(3)]
        T = 3*n
    elif g == 1:
        # All cycle weights are three: divide both balance equations by 3.
        cycles = [(x,1) for x in range(3)]
        T = n
    else:
        cycles = [(0,1)]*3 + [(1,3),(2,3)]
        T = 3*n

    # Store X^u Y^(u+v) for entries in rows 0 and 1. Each row in X
    # is evaluated at Y=2^bits; the global configuration bound prevents carry.
    bits = (comb(n+2,2)**len(cycles)).bit_length()
    mask = (1 << ((2*T+1)*bits))-1
    dp = [1]
    for x,step in cycles:
        A,B,C = [m*c[(r-x)%3] for r in range(3)]
        lo,hi = max(0,n-B-C), min(A,n)
        end = min(T, len(dp)-1+step*hi)
        num = [0]*(end+1)
        # For a given u, u+v ranges from max(u,n-C) to min(u+B,n).
        # After multiplication by Y^step-1 only two boundary terms remain.
        def interval(left,right,slope,offset,sign):
            if left>right:
                return
            p,q = step*left, step*(right+1)
            sh = step*bits
            a = (slope*left+offset)*sh
            b = (slope*(right+1)+offset)*sh
            for rem in range(step):
                run = 0
                for i in range(p+rem,end+1,step):
                    if slope:
                        run <<= sh
                    if i-p < len(dp):
                        run += dp[i-p] << a
                    if 0 <= i-q < len(dp):
                        run -= dp[i-q] << b
                    num[i] += sign*run
        interval(lo,min(hi,n-C),0,n-C,-1)
        interval(max(lo,n-C+1),hi,1,0,-1)
        interval(lo,min(hi,n-B),1,B+1,1)
        interval(max(lo,n-B+1),hi,0,n+1,1)
        divisor = (1 << (step*bits))-1
        dp = []
        for v in num:
            q,r = divmod(v,divisor)
            assert not r and q>=0
            dp.append(q & mask)
    return (dp[T] >> (2*T*bits)) if T<len(dp) else 0

def slow(s,c,m,g):
    # Independent DP in the untransformed two row totals.
    n=s*m
    if g==3:
        return sum(1 for u in range(m*c[0]+1) for v in range(m*c[1]+1)
                   if 0<=n-u-v<=m*c[2])**3
    lengths = ([1,1,1] if g==0 else [3] if g==1 else None)
    dp = {(0,0):1}
    for x in range(3):
        A,B,C = [m*c[(r-x)%3] for r in range(3)]
        for step in (lengths or ([1,1,1] if x==0 else [3])):
            opts = [(step*u,step*v) for u in range(A+1) for v in range(B+1)
                    if 0<=n-u-v<=C]
            out={}
            for (p,q),f in dp.items():
                for u,v in opts:
                    key = (p+u,q+v)
                    if max(key)<=3*n:
                        out[key]=out.get(key,0)+f
            dp=out
    return dp.get((3*n,3*n),0)

for s,c,expected in [(2,(1,1,2),(28153745425,325,27091,15625)),
                     (3,(1,2,3),(2552926297965,825,227481,91125))]:
    assert tuple(packed_count(s,c,4,g) for g in range(4))==expected

def delta(row):
    out=[]
    while row:
        out.append(row[0])
        row=[b-a for a,b in zip(row,row[1:])]
    return out

dets=[]
for tr in (17,-1,5,2):
    p=(17-tr)//3
    d=[1]
    for f in [[1,-1]]*(17-2*p)+[[1,1,1]]*p:
        b=[0]*(len(d)+len(f)-1)
        for i,v in enumerate(d):
            for j,w in enumerate(f):
                b[i+j]+=v*w
        d=b
    dets.append([(3*i,v) for i,v in enumerate(d) if v])

def split(t):
    e,z,b,a=t
    out=[]
    for v,d in [(e+2*z+6*b+18*a,27),(e+2*z+6*b-9*a,27),
                (e+2*z-3*b,27),(e-z,9)]:
        q,r=divmod(v,d)
        assert not r
        out.append(q)
    return out

def test(s,c):
    deg=(16,4,8,6)
    per=(1,3,3,1)
    model={}
    def ev(g,m):
        x,r=divmod(m,per[g])
        return sum(v*comb(x,i) for i,v in enumerate(model[g,r]))
    for g,(d,p) in enumerate(zip(deg,per)):
        for r in range(p):
            model[g,r]=delta([packed_count(s,c,r+p*i,g) for i in range(d+1)])
            extra=r+p*(d+1)
            assert ev(g,extra)==packed_count(s,c,extra,g)
        assert ev(g,1)==slow(s,c,1,g)
    if (s,c)==(3,(2,2,2)):
        assert all(ev(g,2)==slow(s,c,2,g) for g in range(4))

    memo={}
    def at(m):
        if m not in memo:
            memo[m]=tuple(ev(g,m) for g in range(4))
        return memo[m]
    def mults(D):
        F=[at(D*m) for m in range(51)]
        trace=[tuple(sum(w*F[k-i][g] for i,w in d if i<=k)
                     for g,d in enumerate(dets)) for k in range(51)]
        return trace,[split(t) for t in trace]
    signs=[0,0,0]
    for r in (1,2,3):
        vals=[mults(r+3*i)[1] for i in range(18)]
        for k in range(51):
            for h in range(4):
                row=[v[k][h] for v in vals]
                co=delta(row[:17])
                assert sum(v*comb(17,i) for i,v in enumerate(co))==row[17]
                for i,z in enumerate(co):
                    signs[1+(z>0)-(z<0)]+=1
                    if z<0:
                        print("negative Newton coefficient",s,c,r,k,h,i,z,
                              "sampled multiplicities",row,flush=True)
                        return signs,False
    if (s,c)==(3,(2,2,2)):
        t,v=mults(1)
        print("hexagonal columns s=3,c=(2,2,2): F1 F4 T4 M4 top Mtop",
              at(1),at(4),t[4],v[4],max(i for i,w in enumerate(v) if any(w)),
              next(w for w in reversed(v) if any(w)),flush=True)
    return signs,True

# Normalize caps to <=s. Complementing each entry in its interval sends
# s to sum(c)-s, so omit that side if it has strictly smaller margin.
# Permuting relative offsets is generated by a translation and a reversal.
# Omit the rectangle rays already proved and nonprimitive dilation rays.
start=monotonic()
total=[0,0,0]
ncases=0
for s in range(1,7):
    n=0
    by_margin=[0,0,0]
    for c in combinations_with_replacement(range(1,s+1),3):
        if sum(c)<2*s or gcd(s,*c)>1 or (c[2]==s and c[0]+c[1]==s):
            continue
        if monotonic()-start>235:
            print("time guard, first untested",s,c,"finished rays",ncases,
                  "cumulative Newton signs",total,flush=True)
            raise SystemExit
        counts,ok=test(s,c)
        if not ok:
            raise SystemExit
        n+=1
        ncases+=1
        total=[a+b for a,b in zip(total,counts)]
        by_margin=[a+b for a,b in zip(by_margin,counts)]
    print("margin",s,"additional primitive rays",n,"Newton signs",by_margin,
          "cumulative rays",ncases,"cumulative signs",total,flush=True)
```
