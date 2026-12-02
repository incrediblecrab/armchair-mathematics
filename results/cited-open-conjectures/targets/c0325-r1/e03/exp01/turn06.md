```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def partitions(n,hi):
    if n==0:
        yield ()
    for h in range(min(n,hi),0,-1):
        for t in partitions(n-h,h):
            yield (h,)+t

@lru_cache(None)
def signatures(k,op):
    # k points of this color; S consists of the leaf sets to be centered
    # at opposite points. Every point must leave two unused incident edges.
    ans=[]
    for cl in partitions(k,op-2):
        m=len(cl)
        if m<2: continue
        P=C(k,2)-sum(C(c,2) for c in cl)
        if P<op: continue
        # A secant of h leaves omits some colored point (at least op
        # distinct secants are needed). From that point at most one of
        # its h joining lines is the pencil line through the singleton.
        H=min(m,op-1)
        if H<2: continue
        pref=[0]; pp=[0]
        for c in cl:
            pp.append(pp[-1]+c*pref[-1]); pref.append(pref[-1]+c)
        weights=sorted((c*(k-c) for c in cl),reverse=True)
        def record(st):
            N=len(st); e=sum(st)
            if N<op or N<cl[0]*cl[1] or e>k*(op-2): return
            # Melchior on this color and the singleton.
            if sum(2-c for c in cl)+sum(3-h for h in st)<3: return
            ns=Counter(st)
            for t in range(1,m+1):
                hi=sum(min(h,t)*(h-1)*v for h,v in ns.items())
                lo=sum(max(0,h-m+t)*(h-1)*v for h,v in ns.items())
                if sum(weights[:t])>hi or sum(weights[m-t:])<lo: return
                hi=sum(C(min(h,t),2)*v for h,v in ns.items())
                lo=sum(C(max(0,h-m+t),2)*v for h,v in ns.items())
                if pp[t]>hi or (C(sum(cl[m-t:]),2)-sum(C(c,2) for c in cl[m-t:]))<lo: return
            # For each point, its secants split precisely its k-c partners.
            # Bound how many leaves of each size can be absorbed in total.
            bounds={c:[] for c in set(cl)}
            kinds=tuple(ns)
            for c,opts in bounds.items():
                largest_other=max(cl[:cl.index(c)]+cl[cl.index(c)+1:])
                def local(j,rem,num,hits):
                    if rem<0 or num>op-2: return
                    if j==len(kinds):
                        if rem==0 and num>=largest_other: opts.append(hits)
                        return
                    h=kinds[j]
                    for s in range(min(ns[h],rem//(h-1),op-2-num)+1):
                        local(j+1,rem-s*(h-1),num+s,hits+(s,))
                local(0,k-c,0,())
                if not opts: return
            for j,h in enumerate(kinds):
                if not (sum(c*min(z[j] for z in bounds[c]) for c in cl)
                        <=h*ns[h]<=sum(c*max(z[j] for z in bounds[c]) for c in cl)): return
            ans.append((cl,st,e,e-len(cl)-len(st)))
        def stars(h,left,out,e):
            if left==0:
                record(out); return
            if h<2 or e+2*((left+C(h,2)-1)//C(h,2))>k*(op-2): return
            if h==2:
                if e+2*left<=k*(op-2): record(out+(2,)*left)
                return
            q=C(h,2)
            for j in range(min(left//q,(k*(op-2)-e)//h)+1):
                stars(h-1,left-j*q,out+(h,)*j,e+j*h)
        stars(H,P,(),0)
    return tuple(ans)

class Spectra:
    def __init__(self,a,b):
        self.a=a; self.b=b
        self.prof=[(r,s,p) for r in range(a+1) for s in range(b+1) for p in (0,1) if r+s+p>=3]
        self.cache={}
        self.base=np.array([(-3*C(a,r)*C(b,s),-(r+s+p)*(r+s+p+3)*C(a,r)*C(b,s))
                            for r,s,p in self.prof],dtype=np.int64)
        self.ord=self.contribution(1,1,0)
        self.base+=a*b*self.ord
    def contribution(self,i,j,k):
        key=i,j,k
        if key in self.cache: return self.cache[key]
        a,b=self.a,self.b
        out=[]
        for r,s,p in self.prof:
            N=r+s+p
            mel=lang=0
            for h in range(max(0,r+i-a),min(r,i)+1):
                A=C(i,h)*C(a-i,r-h)
                for u in range(max(0,s+j-b),min(s,j)+1):
                    t=h+u+p*k
                    if t<2: continue
                    w=A*C(j,u)*C(b-j,s-u)
                    # Collinear restriction correction to Melchior.
                    mel+=w*(3-t+(N if t==N else 0))
                    # Langer's real/complex incidence bound applies when
                    # max t <= 2N/3: 3*I >= N(N+3). Otherwise there is
                    # a unique exceptional line. Its t points see d outside
                    # points each. Merging coincident joining lines saves
                    # at most C(d,2) lines in total, so I>=t+2td-C(d,2).
                    f=3*t
                    if 3*t>2*N:
                        d=N-t
                        lower=max(t+2*t*d-C(d,2),t+t*d+(t if d else 0))
                        f+=max(0,N*(N+3)-3*lower)
                    lang+=w*f
            out.append((mel,lang))
        self.cache[key]=np.array(out,dtype=np.int64)
        return self.cache[key]
    def side(self,T,blue):
        cl,st,e,_=T
        z=-e*self.ord
        for c,m in Counter(cl).items():
            z=z+m*self.contribution(0 if blue else c,c if blue else 0,1)
        for h,m in Counter(st).items():
            z=z+m*self.contribution(1 if blue else h,h if blue else 1,0)
        return z

def run(a,b):
    A=signatures(a,b); B=signatures(b,a)
    if not A or not B:
        return (len(A),len(B),0,0,0),[]
    E=Spectra(a,b)
    bv=np.stack([E.side(t,True) for t in B])
    ec=np.array([t[2] for t in B]); fc=np.array([t[3] for t in B])
    counts=[0,0,0]; examples=[]
    for i,t in enumerate(A):
        inds=np.flatnonzero((ec+t[2]<=a*b)&(2*(fc+t[3])<=a*b-a-b-3))
        if a==b: inds=inds[inds>=i]
        counts[0]+=len(inds)
        if not len(inds): continue
        spec=bv[inds]+(E.base+E.side(t,False))
        mm=np.all(spec[:,:,0]>=0,axis=1)
        ok=mm & np.all(spec[:,:,1]>=0,axis=1)
        counts[1]+=int(mm.sum()); counts[2]+=int(ok.sum())
        for j in inds[ok][:max(0,2-len(examples))]:
            examples.append((t[:2],B[j][:2]))
    return (len(A),len(B),*counts),examples

print("Entries: one-color spectra A,B; pairs passing full Melchior; "
      "then all color-count averaged Melchior; then also averaged Langer.",flush=True)
print("Capacity used on k-leaf side: k*(op-2), not k*op-2*op.",flush=True)
start=monotonic()
for total in range(8,21):
    nz=[]
    for a in range(3,total//2+1):
        b=total-a
        if a*b<2*total or b>C(a,2): continue
        stats,ex=run(a,b)
        print((a,b),stats,flush=True)
        if ex: nz.append((a,b))
        if (a,b) in ((6,9),(7,9),(8,8),(8,9),(9,9)) and ex: print("EXAMPLE SPECTRA",ex[0],flush=True)
    print("COLORED TOTAL",total,"unexcluded sizes",nz,"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>210: break
```
