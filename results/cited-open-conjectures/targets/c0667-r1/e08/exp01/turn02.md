```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="edge-gap-", dir="."))
print("workspace:", work, flush=True)
src = r'''
from functools import lru_cache
from math import isqrt
from collections import defaultdict, Counter
from pathlib import Path
import pickle

S = 1 << 80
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

def csqrt(i):
    return isqrt(i-1)+1 if i else 0

@lru_cache(None)
def broom(D,k):
    # w has k leaf children off the specified D-edge path from w to a.
    weights = ((k,) if k else ()) + (1,)*D
    def pd(a):
        u,v = 1,a
        for e in weights:
            u,v = v,a*v-e*S*S*u
            if v <= 0:
                return False
        return a > 0
    lo,hi = 0,8*S
    while hi-lo>1:
        mid=(lo+hi)//2
        if pd(mid): hi=mid
        else: lo=mid
    return lo,hi

@lru_cache(None)
def pathnum(D,x):
    if not D: return 1
    a,b=1,x
    for _ in range(1,D):
        a,b=b,x*b-S*S*a
    return b

# A bucket key is (h,D,b). b counts the off-path vertices whose parent
# towards the specified path is NOT w. Thus exactly m-b are adjacent to w.
@lru_cache(None)
def bucket(key):
    h,D,b=key
    m=h-D-1
    d=m-b+int(D>0)
    if d<3: return None  # r<=d at a Perron maximum, and r>2
    lo=max(2*S+S//162, broom(D,m-b)[0])
    # Relocate the parent edge of every misplaced vertex to w.
    # The original Perron vector certifies that this does not lower radius.
    hi=min(d*S,broom(D,m)[1])
    s=b+int(D>=2)  # upper bound on the number of distance-two vertices
    M=(h-1-d)*S
    if D:
        M=min(M,2*S+csqrt((b*b+4)*S*S))  # Lemma 4.3 on H-w
    # From Lemma 4.4, either r²<=M or (r²-d)(r²-M)<=s.
    sq=(d*S+M+csqrt((d*S-M)**2+4*s*S*S)+1)//2
    hi=min(hi,csqrt(sq*S))
    if lo>hi: return None
    return lo,hi,M,s

@lru_cache(maxsize=200000)
def mass(key,lo,hi):
    h,D,b=key
    M,s=bucket(key)[2:]
    w=max(S//h,lo*(lo-S)//(2*((h-1)*S-lo)))  # Lemma 6.3
    L=max(0,h-D-1-2*b)  # at least this many off-path leaves adjacent to w
    w=max(w,S*lo**2//(h*lo**2-L*(lo**2-S*S)))
    diff=lo**2//S-M
    if diff>0:
        w=max(w,S*diff**2//(2*diff**2+2*s*S*S))
    return (w << (160*D))//pathnum(D,hi)**2  # Lemma 6.4; units S

@lru_cache(None)
def keys(h):
    return [q for D in range(h) for b in range(h-D)
            if bucket(q:=(h,D,b)) is not None]

def coarse(n):
    u=U(n)
    # A contender has beta>2 by the inequalities checked on turn 1.
    # At x=min(r1,r2)+u/S, if x>both radii, x-r_i<=u/S.
    # Pairing ±r_i in the root resolvent gives
    # R_i(x) >= 1/x + (alpha_i²/(u/S))*(2/(2+u/S))².
    c=4*S**3//(2*S+u)**2
    def prod_reject(a,b,xtop):
        base=S*S//xtop
        return (base+a*c//u)*(base+b*c//u)>=S*S
    tables={}
    for h in range(6,n-5):
        rows=[]
        for q in keys(h):
            lo,hi=bucket(q)[:2]
            m=mass(q,lo,hi)
            if not prod_reject(m,0,hi+u): rows.append((q,lo,hi,m))
        tables[h]=rows
    save=[]
    for h in range(6,n//2+1):
        for A,la,ha,ma in tables[h]:
            for B,lb,hb,mb in tables[n-h]:
                if h==n-h and A>B: continue
                ht=min(ha,hb)+u
                if max(la,lb)>=ht or prod_reject(ma,mb,ht): continue
                # Conditional on failure of radius separation, improve both
                # path transfers with the partner's radius interval.
                l=max(la,lb)-u
                m1=mass(A,max(la,l),min(ha,ht))
                m2=mass(B,max(lb,l),min(hb,ht))
                if not prod_reject(m1,m2,ht):
                    save.append((A,B))
    return save

if __name__=="__main__":
    out={}
    print("order  surviving bucket pairs  positive-defect pairs  largest b  smaller-side orders")
    for n in list(range(35,42))+list(range(21,35))+list(range(42,50)):
        p=out[n]=coarse(n)
        pos=[(a,b) for a,b in p if a[2] or b[2]]
        print(n,len(p),len(pos),max((max(a[2],b[2]) for a,b in pos),default=0),
              sorted(set(a[0] for a,b in p)),flush=True)
    with Path(__file__).with_name("coarse.pkl").open("wb") as f: pickle.dump(out,f)
'''
p = work / "screen.py"
with p.open("x") as f:
    f.write(src)
exec(compile(src, str(p), "exec"), {"__name__":"__main__", "__file__":str(p)})
```
