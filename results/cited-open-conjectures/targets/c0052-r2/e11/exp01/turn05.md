```python
from functools import cache
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import product
from math import comb, gcd
import time, numpy as np, sympy as sp

start=time.monotonic()
w=sp.Symbol("w")

# Independent ordered-forest enumeration, without the insertion operator.
@cache
def forest(counts,level):
    if not any(counts): return {(0,0,0):1}
    i=next(i for i,c in enumerate(counts) if c)
    out=Counter()
    for sub in product(*(range(int(j==i),n+1) for j,n in enumerate(counts))):
        rest=tuple(n-v for n,v in zip(counts,sub))
        for (x,y),a in tree(sub,level).items():
            for (u,v,p),b in forest(rest,level).items():
                out[x+u,y+v,1-p]+=a*b
    return out

@cache
def tree(counts,level):
    i=next(i for i,c in enumerate(counts) if c)
    rest=list(counts); rest[i]-=1
    out=Counter()
    for (x,y,p),a in forest(tuple(rest),1-level).items():
        out[x+int(not level and not p),y+int(level and not p)]+=a
    return out

raw=Counter()
for (ee,oe),n in tree((1,3,7,3),0).items():
    if ee//2==0: raw[oe//2]+=n
assert [raw[j] for j in range(7)]==[1,727,14411,35590,14411,727,1]
print("independent tree row (3,7,3), i=0:",sorted(raw.items()),flush=True)

@cache
def num(k,h):
    if k==0: return {(0,0):1}
    out=defaultdict(int)
    uv=((0,1,1),(2,1,1),(1,0,1)) if h else ((0,0,1),(2,0,1),(1,1,4))
    for (a,i),v in num(k-1,max(0,h-1)).items():
        for b,j,c in uv: out[a+b,i+j]+=v*c
    return out

@cache
def numder(k,h,j):
    out=defaultdict(int)
    for (a,i),v in num(k,h).items():
        if a:
            for (b,z),u in num(j,j).items(): out[a+b,i+z]+=a*v*u
    return out

@cache
def den(d,n):
    if n<0 or n%2: return 0
    return comb(d+n//2-1,n//2) if d else int(n==0)

@cache
def extract(k,h,j,q):
    d=2*(k+j); X=[0]*(k+j+1); Y=X.copy()
    for (a,i),v in num(k+j,h+j).items():
        X[i]+=v*den(d,q-a)
        if j: Y[i]+=4*k*v*den(d+1,q-a-2)
    if j:
        for (a,i),v in numder(k,h,j).items(): Y[i]+=v*den(d,q-a)
    return tuple((i,x,y) for i,(x,y) in enumerate(zip(X,Y)) if x or y)

@cache
def col(k,h,j,r,e):
    q=r-j
    if j and e+q<j: return ()
    b=comb(e+q-1,j-1) if j else 1
    out=[]
    for i,X,Y in extract(k,h,j,q):
        if j:
            x,rem=divmod(b*(e*X+Y),j)
            assert rem==0
        else: x=X
        if x: out.append((i,x))
    return out

@cache
def bw(t,u): return tuple(comb(t,i) for i in range(u+1))

class Engine:
    def __init__(self,s): self.s,self.K,self.R=s,6+s,12+s
    def cap(self,m): return min(m,self.R+((m-self.R)&1))
    @cache
    def base(self,m,k):
        p=max(1,2*k-1,self.R-m)
        return p+((self.s-m-p)&1)
    @cache
    def layout(self,m):
        return tuple((k,h,u) for k in range(1,self.K+1)
                     for h in range((self.s-m)&1,k+1,2) for u in range(self.K-k+1))
    @cache
    def idx(self,m): return {x:i for i,x in enumerate(self.layout(m))}
    def terminal(self):
        W=np.zeros((len(self.layout(0)),4),object)
        for j in range(4): W[self.idx(0)[self.K,self.s+2*j,0],j]=1
        return W
    def mat(self,m,r):
        K=self.K; child=self.cap(m+r); cols=self.idx(m)
        n=len(self.layout(child))
        empty=m+r>=self.R and (m+r-self.s)%2==0
        out=np.zeros((n+int(empty),len(cols)),object)
        states=[(k,h,self.base(child,k),K-k,i) for i,(k,h,u) in enumerate(self.layout(child)) if not u]
        if empty: states.append((0,0,0,0,n))
        for k,h,p0,d,idx in states:
            vals=[]
            for z in range(d+1):
                p=p0+2*z; e=p+1-2*k; row=[0]*len(cols)
                for j in range(min(r,K-k)+1):
                    l=k+j
                    if not l: continue
                    t=(p+r-self.base(m,l))//2
                    if t<0: continue
                    v=bw(t,min(t,K-l))
                    for i,c in col(k,h,j,r,e):
                        pos=cols[l,i,0]
                        row[pos:pos+len(v)]=[c*x for x in v]
                vals.append(row)
            vals=np.array(vals,object)
            for u in range(d+1):
                out[idx+u]=vals[0]
                vals=vals[1:]-vals[:-1]
        return out
    @cache
    def op(self,m,r,tail):
        if tail:
            v=np.stack([self.mat(m,r+2*j) for j in range(3*self.K+1)])
            blocks=[]
            while len(v):
                blocks.append(v[0].copy())
                v=v[1:]-v[:-1]
            a=np.vstack(blocks)
        else: a=self.mat(m,r)
        rr,cc=np.nonzero(a)
        rows,idx=np.unique(rr,return_index=True); vv=a[rr,cc]
        assert all(x>0 for x in vv)
        bound=int(max(vv,default=0)).bit_length()+len(self.layout(m)).bit_length()+1
        return len(a),rows,idx,cc,vv,bound
    def pull(self,m,r,W,tail):
        n,rows,idx,cc,vv,bound=self.op(self.cap(m),r,tail)
        Z=np.zeros((n,4),object)
        if len(idx):
            bits=bound+int(max(W.flat)).bit_length(); base=1<<bits
            pack=((W[:,3]*base+W[:,2])*base+W[:,1])*base+W[:,0]
            v=np.add.reduceat(vv*pack[cc],idx)
            for j in range(4):
                Z[rows,j]=v & (base-1)
                v=v>>bits
            assert not np.any(v)
        return Z

def disc(D):
    A,B,C,E=D
    return B*B*C*C-4*E*B**3-4*A*C**3-27*A*A*E*E+18*A*B*C*E

@cache
def roots(D,bits):
    A,B,C,E=D
    if not B or not C or (disc(D)<0 if E else B*B<4*A*C): return None
    P=sp.Poly.from_list([-E,C,-B,A],gens=w,domain=sp.ZZ)
    out=[]
    for (l,h),mult in P.intervals(eps=sp.Rational(1,1<<bits)):
        out.extend([(F(l),F(h))]*mult)
    if not E: out.append((None,None))
    return out

def rational(lo,hi):
    if hi is None: return lo+1
    if lo==hi: return lo
    m=(lo+hi)/2
    for d in (16,64,256,1024,65536):
        f=m.limit_denominator(d)
        if lo<f<hi: return f
    return m

def fit(active):
    for bits in (14,32,80):
        rr=[roots(D,bits) for D in active]
        if any(z is None for z in rr): return None
        cand=[]
        for j in (0,1):
            lo=max(z[j][0] for z in rr)
            hi=min((z[j+1][1] for z in rr if z[j+1][1] is not None),default=None)
            if hi is not None and (hi<=0 or lo>hi): return None
            lo=max(z[j][1] for z in rr)
            hi=min((z[j+1][0] for z in rr if z[j+1][0] is not None),default=None)
            if hi is not None and lo>hi: break
            cand.append(rational(lo,hi))
        if len(cand)==2 and 0<cand[0]<cand[1]: return tuple(cand)
    return None

def ev(Z,f):
    p,q=f.numerator,f.denominator
    return Z[:,0]*q**3-Z[:,1]*(p*q*q)+Z[:,2]*(p*p*q)-Z[:,3]*p**3

def separate(Z,initial):
    a,b=initial; active=set()
    while True:
        bad1=np.flatnonzero(ev(Z,a)>0); bad2=np.flatnonzero(ev(Z,b)<0)
        if not len(bad1) and not len(bad2): return a,b
        old=len(active)
        for bad in (bad1,bad2):
            for i in (*bad[:2],*bad[-2:]):
                D=tuple(map(int,Z[i])); c=gcd(*D)
                active.add(tuple(x//c for x in D))
        assert old<len(active)
        ab=fit(active)
        if ab is None: return None
        a,b=ab

def run(s):
    T=Engine(s)
    ab0=(F(1,16),F(1)) if not s else (F(1,10),F(4,3))
    A=[ab0[0]]; B=[ab0[1]]
    def certified(Z,learn):
        if learn:
            ab=separate(Z,ab0)
            if ab is None: return False
            if ab==ab0: return True
            a=next((x for x in A if x<ab[1] and max(ev(Z,x))<=0),None)
            if a is None:
                a=ab[0]; A.append(a)
            if not any(a<y and min(ev(Z,y))>=0 for y in B):
                B.append(ab[1])
            return True
        # The second pass uses only these finite lists and integer signs.
        a=next((x for x in A if max(ev(Z,x))<=0),None)
        if a is None: return False
        for y in B:
            if min(ev(Z,y))>=0:
                if a<y or any(x<y and max(ev(Z,x))<=0 for x in A):
                    return True
        return False

    for learn in (True,False):
        front=[((),T.terminal())]; counts=[]; closed=empty=0; used_actual=None
        for depth in range(1,16):
            nxt=[]
            for suffix,W in front:
                m=sum(suffix)
                for r in range(1,T.R+2):
                    tail=r>=T.R
                    Z=T.pull(m,r,W,tail)
                    if certified(Z,learn):
                        closed+=1
                        continue
                    assert not tail,(s,r,suffix)
                    parts=(r,)+suffix
                    n=len(T.layout(T.cap(m+r)))
                    if len(Z)>n:
                        D=tuple(map(int,Z[n]))
                        if D[3] and disc(D)<0:
                            t=sp.Symbol("t")
                            P=sp.Poly(sum(c*t**j*(1+t)**(6-2*j) for j,c in enumerate(D)),t)
                            Q=P.sqf_part()
                            print("COUNTEREXAMPLE",parts,sum(parts)//2-6,D,P.as_expr(),
                                  Q.degree(),Q.count_roots(-sp.oo,sp.oo),flush=True)
                            raise SystemExit
                        assert certified(Z[n:n+1],learn),(parts,D)
                        empty+=1
                        if used_actual is None or disc(D)<used_actual[0]:
                            used_actual=(disc(D),parts,D)
                    nxt.append((parts,Z[:n].copy()))
            front=nxt; counts.append(len(nxt))
            if not front: break
        assert not front
        print("parity",s,"pass","learn" if learn else "fixed-menu verification",
              "A",list(map(str,A)),"B",list(map(str,B)),"open counts",counts,
              "closed",closed,"empty-prefix sign certificates",empty,
              "min direct discriminant",used_actual,"seconds",round(time.monotonic()-start,1),flush=True)
run(0)
run(1)
```
