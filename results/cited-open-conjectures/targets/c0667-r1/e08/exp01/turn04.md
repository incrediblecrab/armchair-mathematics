```python
from functools import lru_cache as cache
from math import isqrt, comb

S = 1 << 80
Q = 1 << 15
UU = (1660262242075463263485,830111802790747070094,415052974184914723938,
207526051008865392075,103762961456164051913,51881471434241474733,
25940734382469637828,11884224409085361117,5314786716669379082,
2376844875754197448,1062957342718407274,475368975088830685,
212591468537475752,95073795017148790,39677753224923472,16198374923521498,
6612958870820319,2699729153920231,1102159811803386,449954858986705,
183693301967231,73336729881188,27718678461764,10476675697313,3959811208824,
1496667956759,565687315547,213809708109,80812473650)
logged = (605434466932,247167586112,100905744488,41194597685,16817624080,
          6865766280,2802937346)

def U(n):
    return ((logged[n-35]+2)<<16) if 35 <= n <= 41 else UU[n-21]

def ceildiv(a,b): return -(-a//b)
def csqrt(i): return isqrt(i-1)+1 if i else 0

@cache(None)
def broom(D,k):
    weights = ((k,) if k else ()) + (1,)*D
    def pd(a):
        u,v = 1,a
        for e in weights:
            u,v = v,a*v-e*S*S*u
            if v <= 0: return False
        return a > 0
    lo,hi = 0,8*S
    while hi-lo>1:
        mid=(lo+hi)//2
        if pd(mid): hi=mid
        else: lo=mid
    return lo,hi

@cache(maxsize=200000)
def pn(D,x):
    if not D: return 1
    a,b=1,x
    for _ in range(1,D): a,b=b,x*b-S*S*a
    return b

@cache(None)
def bucket(key):
    h,D,b=key
    m=h-D-1
    d=m-b+int(D>0)
    if d<3: return None
    lo=max(2*S+S//162, broom(D,m-b)[0])
    hi=min(d*S,broom(D,m)[1])
    s=b+int(D>=2)
    M=(h-1-d)*S
    if D: M=min(M,2*S+csqrt((b*b+4)*S*S))
    sq=ceildiv(d*S+M+csqrt((d*S-M)**2+4*s*S*S),2)
    hi=min(hi,csqrt(sq*S))
    return (lo,hi,M,s) if lo<=hi else None

@cache(None)
def keys(h):
    return [q for D in range(h) for b in range(h-D)
            if bucket(q:=(h,D,b)) is not None]

@cache(maxsize=150000)
def mass(key,lo,hi):
    h,D,b=key
    m=h-D-1
    if not b:
        # Exact broom norm, bounding all its terms outwards.
        t=[ceildiv(S*pn(j,hi)**2,1<<(160*j)) for j in range(D+1)]
        return S*S//(sum(t)+ceildiv(m*t[-1]*S*S,lo*lo))
    M,s=bucket(key)[2:]
    w=max(S//h,lo*(lo-S)//(2*((h-1)*S-lo)))
    L=max(0,m-2*b)
    w=max(w,S*lo**2//(h*lo**2-L*(lo**2-S*S)))
    diff=lo**2//S-M
    if diff>0: w=max(w,S*diff**2//(2*diff**2+2*s*S*S))
    return (w<<(160*D))//pn(D,hi)**2

@cache(None)
def loaded_upper(loads):
    # Scaled Schur determinant on a path with the indicated leaf counts.
    def pd(a):
        u,v=0,1
        aa,qq=a*a,Q*Q
        for k in loads:
            u,v=v,(aa-k*qq)*v-aa*qq*u
            if v<=0: return False
        return True
    l,h=2*Q,8*Q
    assert pd(h)
    while h-l>1:
        t=(l+h)//2
        if pd(t): h=t
        else: l=t
    return h*(S//Q)

@cache(None)
def concentration(D,m,t):
    # Keep a parent-closed prefix of t misplaced vertices and move the
    # rest to w; the original Perron vector witnesses nondecrease.
    # Above sqrt(t), each retained component of size j loads its attachment
    # by <=j/x. A diagonal load of trace <=t/x is bounded in the Schur
    # test by convexity from the tests placing ALL t leaves at one vertex.
    v=[m-t]+[0]*D
    vals=[]
    for j in range(1,D+1):
        v[j]=t
        vals.append(loaded_upper(tuple(v)))
        v[j]=0
    if m>t: vals.append(loaded_upper((t,m-t-1)+(0,)*D))
    hi=max(vals)
    assert hi*hi>t*S*S
    return hi

@cache(None)
def refined(key):
    h,D,b=key
    lo,hi=bucket(key)[:2]
    for t in range(1,b+1): hi=min(hi,concentration(D,h-D-1,t))
    return lo,hi

J=6
@cache(None)
def moments(key):
    # Lower bounds on (A^(2j))[a,a] from the induced broom skeleton.
    h,D,b=key
    k=h-D-1-b
    v=[0]*(D+2)
    v[D+1]=1  # coordinates: common off-path leaf, w, ..., a
    out=[]
    for i in range(2*J+1):
        if i%2==0: out.append(v[-1])
        v=[v[1], k*v[0]+(v[2] if D else 0)]+[
            v[j-1]+(v[j+1] if j+1<len(v) else 0) for j in range(2,len(v))]
    return tuple(out)

def test(n):
    u=U(n)
    c=4*S**3//(2*S+u)**2
    tailfac=(S*(2*S)**(2*J+2))//((2*S+u)**(2*J+2))
    def reject(a,b,xtop):
        base=S*S//xtop
        return (base+a*c//u)*(base+b*c//u)>=S*S

    @cache(maxsize=30000)
    def regular(key,x):
        # Polynomial part of the paired spectral-measure expansion.
        # All quantities are lower bounds in units S.
        z=0
        for v in reversed(moments(key)):
            z=v*S+z*S*S//(x*x)
        return z*S//x

    def survives(A,B):
        la,ha=refined(A); lb,hb=refined(B)
        if la>ha or lb>hb: return False
        def interval(l,h,depth):
            # The unknown smaller radius is in [l,h]/S. Failure of radius
            # separation implies each radius is strictly below x=r_min+U.
            X=h+u
            if max(la,lb)>=X: return False
            def rr(K,L,H):
                L=max(l,L)
                m=mass(K,L,min(X,H))
                # After J terms, the two Perron poles alone contribute
                # m/(x-r_i) * (2r_i/(x+r_i))*(r_i/x)^(2J+1).
                # Here r_i>=2, x<=r_i+U and x-r_i<=min(U,X/S-L/S).
                return regular(K,X)+m*tailfac//min(u,X-L)
            if rr(A,la,ha)*rr(B,lb,hb)>=S*S: return False
            if depth==0 or h-l<=1: return True
            mid=(h+l)//2
            return interval(l,mid,depth-1) or interval(mid,h,depth-1)
        l=max(2*S,max(la,lb)-u)
        h=min(ha,hb)
        return l<=h and interval(l,h,7)

    tables={}
    for h in range(6,n-5):
        rows=[]
        for q in keys(h):
            lo,hi=bucket(q)[:2]
            m=mass(q,lo,hi)
            if not reject(m,0,hi+u): rows.append((q,lo,hi,m))
        tables[h]=rows
    out=[]
    for h in range(6,n//2+1):
        for A,la,ha,ma in tables[h]:
            for B,lb,hb,mb in tables[n-h]:
                if h==n-h and A>B: continue
                ht=min(ha,hb)+u
                if max(la,lb)>=ht or reject(ma,mb,ht): continue
                if survives(A,B): out.append((A,B))
    return out

print("order; surviving broom pairs; all positive-defect survivors as (h,D,b,D',b')",flush=True)
for n in (*range(35,42),*range(21,35),*range(42,50)):
    rows=test(n)
    pos=[(*a,b[1],b[2]) for a,b in rows if a[2] or b[2]]
    print(n,len(rows)-len(pos),pos,flush=True)
```
