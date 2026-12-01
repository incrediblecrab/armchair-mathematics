```python
from math import comb, factorial, gcd
from functools import reduce
from itertools import combinations
from time import monotonic
from fractions import Fraction

start = monotonic()

def geometry(s,t,k):
    A=(1<<s)-1
    B=((1<<t)-1)<<s
    full=(1<<(s+t+k))-1
    def rk(x):
        return min(2,(x&A).bit_count())+min(2,(x&B).bit_count())+(x>>(s+t)).bit_count()
    fs=[a|b|(c<<(s+t))
        for a in [0,A]+[1<<i for i in range(s)]
        for b in [0,B]+[1<<(s+i) for i in range(t)]
        for c in range(1<<k)]
    old=[(rk(x),x) for x in fs if rk(x)<4]
    choices=sorted(x for x in fs if x!=full and rk(x)>=4)
    return full,rk,old,choices

def compute(s,t,k,sizes,planes):
    # For F a primal flat, compute P[F,b], the normalized dual augmented
    # Chow polynomial of (N/F)^* plus b coloops. A proper flat of (N/F)^*
    # is the complement of a nonempty cyclic U. If cl(F+U)=G, its lower
    # interval is the lattice of (N/G)^* plus |G-F|-|U| coloops.
    full,rk,old,_=geometry(s,t,k)
    assert all(rk(x&y)<=2 for x,y in combinations(planes,2))
    fs=sorted([(h,x) for h,x in old if h<3 or not any(x&p==x for p in planes)]
              +[(3,p) for p in planes]+[(4,full)])
    h=[v for v,x in fs]
    f=[x for v,x in fs]
    size=[sum(a for j,a in enumerate(sizes) if x>>j&1) for x in f]
    n=sum(sizes)
    W=factorial(n).bit_length()+8
    Z=1<<W
    mask=Z-1
    bn=[[comb(i,j) for j in range(i+1)] for i in range(n+1)]
    below=[[i for i in range(j+1) if f[i]&x==f[i]] for j,x in enumerate(f)]
    above=[[j for j in range(i,len(f)) if f[j]&x==x] for i,x in enumerate(f)]
    spanning={}
    P={}
    for i in reversed(range(len(f))):
        bmax=size[i]
        R=n-size[i]-4+h[i]
        T=[[0]*(R+1) for b in range(bmax+1)]
        for j in above[i]:
            m=size[j]-size[i]
            p=bn[m].copy()
            mid=[a for a in below[j] if f[a]&f[i]==f[i]]
            for a in mid[:-1]:
                for u,v in enumerate(spanning[i,a]):
                    p[u]-=v
            spanning[i,j]=p
            if j==i: continue
            # Inclusion-exclude the coloops of a spanning subset. After
            # deleting distinguished coloops, its closure is a; the deleted
            # elements form a basis of the interval [a,j].
            cyclic=p.copy()
            for a in mid[:-1]:
                d=h[j]-h[a]
                bases=spanning[a,j][d]
                c=(-1)**d*bases
                for u,v in enumerate(spanning[i,a]):
                    cyclic[u+d]+=c*v
            gap=h[j]-h[i]
            assert min(cyclic)>=0 and not any(cyclic[:gap+1])
            pj=P[j]
            for u in range(gap+1,m+1):
                c=cyclic[u]
                if not c: continue
                l=u-gap
                shift=m-u
                for a,ta in enumerate(T):
                    ta[l]+=c*pj[shift+a]
        if i==0:
            # H_r = sum_{d<r} T[R-d] D[r-d-1] for the rank-r truncation,
            # with D_0=1, D_1=-1, D_j=-D_{j-1}-z D_{j-2}.
            ans={}
            prev=prev2=0
            for r in range(1,R+1):
                g=T[0][R-r+1]-prev-(prev2<<W)
                if r>=5:
                    coeff=tuple((g>>(j*W))&mask for j in range((r-1)//2+1))
                    assert g>=0 and g>>(len(coeff)*W)==0 and min(coeff)>0
                    ans[r]=coeff
                prev2,prev=prev,g
            return ans
        pending=[0]*(bmax+1)
        vals=[]
        for a,ta in enumerate(T):
            # Two Horner accumulators evaluate sum_l T_l D_l and
            # sum_l T_l D_{l+1}, without packed-polynomial multiplication.
            u=v=0
            for coef in reversed(ta):
                u,v=coef-u-(v<<W),u
            S0,S1=u,-u-(v<<W)
            val=1 if R+a==0 else -S0-pending[a]
            vals.append(val)
            cur,nxt=S0+val,S1-val
            for b in range(a+1,bmax+1):
                pending[b]+=bn[b][a]*nxt
                cur,nxt=nxt,-nxt-(cur<<W)
        P[i]=vals

def primitive(a):
    while a and a[-1]==0: a.pop()
    if not a: return []
    d=reduce(gcd,a,0)
    return [v//d for v in a]

def sturm(g):
    a=primitive(list(g))
    b=primitive([i*a[i] for i in range(1,len(a))])
    data=[]
    while a:
        data.append(((-1)**(len(a)-1)*a[-1],a[0],a[-1]))
        last=len(a)
        if not b: break
        c=a[:]
        while len(c)>=len(b):
            k=len(c)-len(b)
            m=c[-1]*(1 if b[-1]>0 else -1)
            c=[abs(b[-1])*x for x in c]
            for j,y in enumerate(b): c[k+j]-=m*y
            c=primitive(c)
        a,b=b,[-x for x in c]
    def var(col):
        z=[x>0 for x in col if x]
        return sum(x!=y for x,y in zip(z,z[1:]))
    return len(g)-last,tuple(map(var,zip(*data)))

def ev(g,a,b):
    # b is a power of two.
    w=b.bit_length()-1
    y=g[-1]
    for j,c in enumerate(reversed(g[:-1]),1):
        y=(c<<(w*j))-a*y
    return y

def brackets(g,r):
    k=len(g)-1
    for grid in (1,2,4,8,16,32,64):
        seps=[]
        sign=1
        for e in range(-r-3,12):
            for m in range(grid,2*grid):
                a=m<<max(e,0)
                b=grid<<max(-e,0)
                y=ev(g,a,b)
                if y*sign<0:
                    seps.append((a,b))
                    sign=-sign
                    if len(seps)==k: return seps[:-1]
    raise ArithmeticError(("could not bracket",r,sturm(g)))

def allpacks(choices,rk):
    adj=[sum(1<<j for j,y in enumerate(choices) if j>i and rk(x&y)<=2)
         for i,x in enumerate(choices)]
    def walk(bits,path):
        yield path
        while bits:
            bit=bits&-bits
            bits^=bit
            i=bit.bit_length()-1
            yield from walk(bits&adj[i],path+(i,))
    return list(walk((1<<len(choices))-1,()))

def small(sizes):
    s=t=3
    k=2
    _,rk,_,hs=geometry(s,t,k)
    packs=allpacks(hs,rk)
    base=compute(s,t,k,sizes,())
    singles=[compute(s,t,k,sizes,(p,)) for p in hs]
    counts=[0,0,0]
    for r,g0 in base.items():
        if r<48: continue
        d=len(g0)-1
        aux=brackets(g0,r)
        delta=[tuple(x-y for x,y in zip(g[r],g0)) for g in singles]
        # At each trial separator evaluate the baseline and ALL single
        # plane differences once, then minimize exactly over binary packs.
        bad=set()
        for j,(a,b) in enumerate(aux,1):
            sgn=(-1)**j
            v=sgn*ev(g0,a,b)
            w=[sgn*ev(g,a,b) for g in delta]
            bad.update(i for i,p in enumerate(packs) if v+sum(w[l] for l in p)<=0)
        counts[0]+=len(packs)
        counts[1]+=len(bad)
        seen=set()
        for i in sorted(bad):
            p=packs[i]
            g=tuple(x+sum(delta[l][j] for l in p) for j,x in enumerate(g0))
            if g in seen: continue
            seen.add(g)
            brackets(g,r)
            counts[2]+=1
    print("ALL packings",sizes,"r=48..",max(base),"pack-rank tests, missed initial",
          "separators, distinct rebracketed",counts,flush=True)
    rr=max(base)
    chosen=(79,151)
    pred=tuple(singles[hs.index(chosen[0])][rr][j]+singles[hs.index(chosen[1])][rr][j]-v
               for j,v in enumerate(base[rr]))
    assert compute(s,t,k,sizes,chosen)[rr]==pred
    sf,V=sturm(pred)
    assert sf==len(pred)-1 and V==(sf,0,0)
    print("shared line",chosen,"r",rr,"gamma endpoints",pred[0],pred[-1],
          "gamma Sturm",sf,V,"elapsed",round(monotonic()-start,1),flush=True)

cp=compute(3,3,2,(2,1,1,1,2,1,2,1),(79,151))
assert cp[7]==(85,5901,27101,7996)
print("cyclic-flat complement recurrence matches interval-kernel checkpoint",flush=True)
for sizes in [(8,8,8,8,8,8,8,8),(4,8,8,8,8,8,8,8),
              (1,8,8,8,8,8,8,8),(2,8,8,4,8,8,8,8)]:
    small(sizes)
for sizes in [(8,)*15,(4,)+(8,)*14,(1,2,4,8,8)*3]:
    s=t=k=5
    full,rk,old,hs=geometry(s,t,k)
    A=31
    chosen=[A|(1<<5)|(1<<10),A|(1<<6)|(1<<11),A|(1<<7)|(1<<12),
            A|(1<<13)|(1<<14)]
    # Extend the four prescribed planes on the same long line to an
    # inclusion-maximal compatible packing, preferring large B-flats.
    for p in sorted(hs,key=lambda x:(-x.bit_count(),x)):
        if all(rk(p&q)<=2 for q in chosen):
            chosen.append(p)
    ans=compute(s,t,k,sizes,chosen)
    for r,g in ans.items():
        if r>=48: brackets(g,r)
    r=max(ans)
    g=ans[r]
    sf,V=sturm(g)
    assert sf==len(g)-1 and V==(sf,0,0)
    print("MAXIMAL packing",chosen,"sizes",sizes,"all ranks 48..",r,
          "gamma endpoints",g[0],g[-1],"top gamma Sturm",sf,V,
          "elapsed",round(monotonic()-start,1),flush=True)
```
