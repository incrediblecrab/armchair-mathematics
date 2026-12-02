```python
from pysat.solvers import Solver
from functools import lru_cache
from collections import Counter
import time

def rotations(t,n):
    x=t^(t>>1)
    mask=(1<<n)-1
    for _ in range(n):
        v=x
        h=1
        while h<n:
            v^=v>>h
            h*=2
        yield v
        x=((x<<1)&mask)|(x>>(n-1))

@lru_cache(None)
def H(n,T):
    if T==1<<n: return 0
    f=[]
    b=format(T,f'0{n}b')
    for i,c in enumerate(b):
        if c=='1':
            u=int(b[:i]+'0',2)
            f.append(format(u^(u>>1),f'0{i+1}b'))
    states=sorted({''}|{w[:i] for w in f for i in range(len(w))})
    ids={s:i for i,s in enumerate(states)}
    trans=[]
    for s in states:
        row=[]
        for a in '01':
            v=s+a
            if any(v.endswith(z) for z in f): continue
            while v not in ids: v=v[1:]
            row.append(ids[v])
        trans.append(row)
    trace=0
    for i in range(len(states)):
        v=[0]*len(states)
        v[i]=1
        for _ in range(n):
            w=[0]*len(v)
            for u,ds in enumerate(trans):
                for a in ds: w[a]+=v[u]
            v=w
        trace+=v[i]
    fixed=sum(not any(set(z)=={a} for z in f) for a in '01')
    q,r=divmod(trace+(n-1)*fixed,n)
    assert r==0
    return q

def certify(n,k,m):
    c=(2*m+1)<<k
    hc=H(n,c)
    def first(lo,hi,ok):
        assert ok(hi)
        while lo<hi:
            mid=(lo+hi)//2
            if ok(mid): hi=mid
            else: lo=mid+1
        return lo
    r=first(c-(1<<k)+1,c,lambda t:H(n,t)==hc)-1
    s=first(c+1,c+(1<<k),lambda t:H(n,t)<hc)-1
    assert min(rotations(r,n))==r and min(rotations(s,n))==s and H(n,r+1)==H(n,s)==hc
    x=r^(r>>1)
    dist=min((x^(v^(v>>1))).bit_count() for v in rotations(s,n))
    return dict(n=n,k=k,m=m,c=c,r=r,s=s,i=c-1-r,j=s-c,H=hc,x=x,y=s^(s>>1),distance=dist)

class CNF:
    def __init__(self):
        self.s=Solver(name="cadical195",bootstrap_with=[[1]])
        self.n=1
        self.memo={}
    def new(self):
        self.n+=1
        return self.n
    def add(self,*a):
        if 1 not in a:
            self.s.add_clause([x for x in a if x!=-1])
    def xor(self,a,b):
        if a==b: return -1
        if a==-b: return 1
        if abs(a)==1: return -b if a==1 else b
        if abs(b)==1: return -a if b==1 else a
        sign=1 if (a>0)==(b>0) else -1
        key=tuple(sorted((abs(a),abs(b))))
        if key not in self.memo:
            a,b=key
            v=self.memo[key]=self.new()
            for cls in ((a,b,-v),(-a,-b,-v),(a,-b,v),(-a,b,v)):
                self.s.add_clause(cls)
        return sign*self.memo[key]
    def cmp(self,A,B,guard,less=True,strict=False):
        for a,b in zip(A,B):
            if a==b: continue
            if less: self.add(-guard,-a,b)
            else: self.add(-guard,a,-b)
            if a==-b: return
            diff=self.xor(a,b)
            v=self.new()
            self.add(-guard,diff,v)
            guard=v
        if strict: self.add(-guard)
    def rot(self,t,j):
        n=len(t)
        before=t[j-1]
        after=self.xor(before,t[-1])
        return [self.xor(z,before) for z in t[j:]]+[self.xor(z,after) for z in t[:j]]

def run(n,k,side,budget,pin=None):
    if not k: return 'U'
    f=CNF()
    try:
        p=n-k-1
        P=[-1 if i<k-6 else f.new() for i in range(p)]
        D=[-1]*max(0,k-5)+[f.new() for _ in range(min(5,k))]
        W=[f.new() for _ in range(k)]
        if pin is not None:
            for i,a in enumerate(P): f.add(a if pin>>(p-1-i)&1 else -a)
        def rank(v,h):
            return P+[1 if v else -1]+[a if v else -a for a in h]
        A=rank(side,D)
        B=rank(1-side,D)
        Z=rank(1-side,W)
        f.cmp(D,W,1,strict=True)
        for t in (A,Z):
            end=f.xor(t[-2],t[-1])
            for v in t: f.add(end,-v)
            # A canonical word beginning with 1 must be all ones.
            for i in range(1,n): f.add(-t[0],f.xor(t[i-1],t[i]))
        def missing(t,active,mirror):
            ss=[]
            for j in range(1,n):
                e=f.new()
                ss.append(e)
                R=f.rot(t,j)
                b=p+1-j if j<=p else (p if mirror else 0)
                for a,v in zip(t[:b],R[:b]):
                    f.add(-e,-a,v)
                    f.add(-e,a,-v)
                if mirror and j<=p: f.add(-e,-t[p-j])
                f.cmp(t[b:],R[b:],e,less=False,strict=True)
            f.add(-active,*ss)
        missing(B,1,True)
        # Install both canonical tests in full, with unit propagation from
        # their most significant bits. Do not rely on candidate-model sampling.
        for t in (A,Z):
            for j in range(1,n): f.cmp(t,f.rot(t,j),1)
        holes=set()
        cost0=f.s.accum_stats()['conflicts']
        while True:
            remaining=budget-(f.s.accum_stats()['conflicts']-cost0)
            if remaining<=0: return '?'
            f.s.conf_budget(remaining)
            ans=f.s.solve_limited()
            if ans is None: return '?'
            if not ans: return 'U'
            model=set(f.s.get_model())
            def num(v):
                w=0
                for a in v: w=2*w+int(a in model)
                return w
            m,d,w=map(num,(P,D,W))
            c=(2*m+1)<<k
            rr=lambda v,h:c+h if v else c-1-h
            assert d<w and d<=31
            for v,h in ((side,d),(1-side,w)):
                t=rr(v,h)
                assert min(rotations(t,n))==t
            t=rr(1-side,d)
            assert min(rotations(t,n))<t
            for h in range(d):
                t=rr(1-side,h)
                if min(rotations(t,n))==t:
                    assert h not in holes
                    holes.add(h)
                    F=[1 if h>>i&1 else -1 for i in reversed(range(k))]
                    active=f.new()
                    # active may be false only if D<h.
                    f.cmp(D,F,-active,strict=True)
                    missing(rank(1-side,F),active,False)
                    break
            else:
                return ('S',m,d,w)
    finally:
        f.s.delete()

start=time.monotonic()
controls=Counter()
for n in (6,9,12):
    cs=[t for t in range(1<<n) if min(rotations(t,n))==t]
    for a,b in zip(cs,cs[1:]):
        k=(a^b).bit_length()-1
        m=a>>(k+1)
        c=(2*m+1)<<k
        i,j=c-1-a,b-c
        for side in (0,1):
            u,v=(i,j) if side==0 else (j,i)
            want=(u<v and u<=31)
            if not want and (a+17*side)%23: continue
            result=run(n,k,side,100000,pin=m)
            assert (isinstance(result,tuple) if want else result=='U'),(n,k,m,i,j,side,result)
            controls['SAT' if want else 'UNSAT']+=1
print("pinned cross-checks",dict(controls),flush=True)

# The prior turn excluded the other (n,k,side) triples. Alternate lengths
# and orientations rather than spending the time limit on one length.
unknown={(43,0):range(2,12),(43,1):range(2,11),(47,0):range(2,12),
         (47,1):range(3,14),(53,0):range(2,15),(53,1):range(2,14)}
todo=sorted(((n,k,s) for (n,s),ks in unknown.items() for k in ks),
            key=lambda t:(t[1],t[0],t[2]))
for budget in (2400,16000,80000):
    rem=[]
    for pos,(n,k,side) in enumerate(todo):
        if time.monotonic()-start>255:
            rem.extend(todo[pos:])
            break
        res=run(n,k,side,budget)
        if res=='?': rem.append((n,k,side))
        elif res=='U': print("UNSAT",n,k,("left","right")[side],"budget",budget,flush=True)
        else:
            cert=certify(n,k,res[1])
            assert cert['i']!=cert['j']
            print("certified unequal offsets",cert,flush=True)
    todo=rem
    print("budget",budget,"remaining",todo,"elapsed",round(time.monotonic()-start,1),flush=True)
    if not todo or time.monotonic()-start>255: break
```
