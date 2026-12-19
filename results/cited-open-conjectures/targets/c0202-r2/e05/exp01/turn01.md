```python
import tempfile, pathlib, sys, time
work = pathlib.Path(tempfile.mkdtemp(prefix="ddcut_"))
print("workspace", work, flush=True)
src = r'''
from pysat.solvers import Minisat22
from functools import lru_cache
import time, json

def gray(t):
    return t ^ (t >> 1)

def ranks(t,n):
    x=gray(t)
    M=(1<<n)-1
    out=[]
    for j in range(n):
        v=x
        h=1
        while h<n:
            v ^= v>>h
            h*=2
        out.append(v)
        x=((x<<1)&M)|(x>>(n-1))
    return out

@lru_cache(None)
def H(n,T):
    # All requested n are prime. Trace counts circular words with a marked start.
    if T==1<<n:
        return 0
    bits=f"{T:0{n}b}"
    forbidden=set()
    for i,b in enumerate(bits):
        if b=="1":
            u=int(bits[:i]+"0",2)
            forbidden.add(format(gray(u),f"0{i+1}b"))
    states={""}
    for w in forbidden:
        states.update(w[:i] for i in range(1,len(w)))
    states=sorted(states,key=len)
    index={s:i for i,s in enumerate(states)}
    tr=[]
    for s in states:
        row=[]
        for a in "01":
            v=s+a
            if any(v.endswith(f) for f in forbidden):
                continue
            while v not in index:
                v=v[1:]
            row.append(index[v])
        tr.append(row)
    trace=0
    for i in range(len(tr)):
        v=[0]*len(tr)
        v[i]=1
        for _ in range(n):
            w=[0]*len(tr)
            for u,ds in enumerate(tr):
                for a in ds:
                    w[a]+=v[u]
            v=w
        trace+=v[i]
    fixed=sum(not any(set(f)=={a} for f in forbidden) for a in "01")
    q,rem=divmod(trace+(n-1)*fixed,n)
    assert rem==0
    return q

def certify(n,k,m):
    c=(2*m+1)<<k
    count=H(n,c)
    def first(lo,hi,pred):
        assert pred(hi)
        while lo<hi:
            mid=(lo+hi)//2
            if pred(mid): hi=mid
            else: lo=mid+1
        return lo
    r=first(c-(1<<k)+1,c,lambda t:H(n,t)==count)-1
    s=first(c+1,c+(1<<k),lambda t:H(n,t)<count)-1
    assert min(ranks(r,n))==r and min(ranks(s,n))==s
    assert H(n,r+1)==H(n,s)==count and r<c<=s
    x,y=gray(r),gray(s)
    dist=min((x^gray(t)).bit_count() for t in ranks(s,n))
    return dict(n=n,k=k,m=m,c=c,r=r,s=s,i=c-1-r,j=s-c,x=format(x,f"0{n}b"),
                y=format(y,f"0{n}b"),Cr=r,Cs=s,H=count,distance=dist)

class CNF:
    def __init__(self):
        self.s=Minisat22(bootstrap_with=[[1]])
        self.nv=1
        self.memo={}
    def new(self):
        self.nv+=1
        return self.nv
    def add(self,*a):
        if 1 in a: return
        self.s.add_clause([x for x in a if x!=-1])
    def xor(self,a,b):
        if a==b: return -1
        if a==-b: return 1
        if abs(a)==1: return -b if a==1 else b
        if abs(b)==1: return -a if b==1 else a
        sign=1 if (a>0)==(b>0) else -1
        a,b=sorted((abs(a),abs(b)))
        key=(0,a,b)
        if key not in self.memo:
            v=self.memo[key]=self.new()
            for cls in ((a,b,-v),(-a,-b,-v),(a,-b,v),(-a,b,v)):
                self.s.add_clause(cls)
        return sign*self.memo[key]
    def mux(self,c,a,b):
        if c<0: return self.mux(-c,b,a)
        if c==1 or a==b: return a
        if a==1 and b==-1: return c
        if a==-1 and b==1: return -c
        if a==-b: return self.xor(c,b)
        key=(1,c,a,b)
        if key not in self.memo:
            v=self.memo[key]=self.new()
            for cls in ((-c,-a,v),(-c,a,-v),(c,-b,v),(c,b,-v)):
                self.add(*cls)
        return self.memo[key]
    def gt(self,a,b):
        z=-1
        for u,v in zip(reversed(a),reversed(b)):
            z=self.mux(self.xor(u,v),u,z)
        return z
    def word(self,t):
        return [self.xor(a,b) for a,b in zip([-1]+t,t)]
    def bad(self,t,x,j,start):
        z=-1
        for i in range(len(t)-1,start-1,-1):
            z=self.mux(self.xor(x[i],x[(i+j)%len(t)]),t[i],z)
        return z
    def ends(self,t,x):
        for v in t: self.add(x[-1],-v)
        for v in x: self.add(-t[0],v)

def search(n,k,side,seconds=1.0,conflicts=1200):
    # side=0: bounded left offset; side=1: bounded right offset.
    if k==0: return "U"
    stop=time.monotonic()+seconds
    f=CNF()
    try:
        p=n-k-1
        P=[-1 if i<k-6 else f.new() for i in range(p)]
        D=[-1]*max(0,k-5)+[f.new() for _ in range(min(5,k))]
        W=[f.new() for _ in range(k)]
        def rank(v,off):
            return P+[1 if v else -1]+[a if v else -a for a in off]
        A=rank(side,D)
        B=rank(1-side,D)
        Z=rank(1-side,W)
        X,Y,V=map(f.word,(A,B,Z))
        f.ends(A,X)
        f.ends(Z,V)
        f.add(f.gt(W,D))
        def missing(t,x,active,mirror):
            sel=[]
            for j in range(1,n):
                e=f.new()
                sel.append(e)
                # With a canonical completion Z of the opposite prefix, a
                # losing rotation starting inside that prefix must tie until
                # it leaves the prefix. For the mirror, A also forces a tie
                # up to the first comparison touching the flipped position.
                b=p+1-j if j<=p else (p if mirror else 0)
                for i in range(b):
                    f.add(-e,-f.xor(x[i],x[(i+j)%n]))
                if mirror and j<=p:
                    f.add(-e,-t[p-j])
                f.add(-e,f.bad(t,x,j,b))
            f.add(-active,*sel)
        missing(B,Y,1,True)
        done=[set(),set()]
        holes=set()
        loops=0
        while True:
            loops+=1
            if time.monotonic()>stop and loops>1: return "?"
            f.s.conf_budget(conflicts)
            ans=f.s.solve_limited()
            if ans is None: return "?"
            if not ans: return "U"
            mod=set(f.s.get_model())
            def num(vec):
                v=0
                for a in vec: v=2*v+(a in mod)
                return v
            m,d,w=map(num,(P,D,W))
            c=(2*m+1)<<k
            def rr(v,h): return c+h if v else c-1-h
            assert w>d and d<=31
            assert min(ranks(rr(1-side,d),n))<rr(1-side,d)
            changed=False
            for z,(t,x) in enumerate(((A,X),(Z,V))):
                val=num(t)
                rs=ranks(val,n)
                bad=sorted((rs[j],j) for j in range(1,n) if rs[j]<val)
                for _,j in bad[:4]:
                    assert j not in done[z]
                    done[z].add(j)
                    f.add(-f.bad(t,x,j,0))
                    changed=True
            for h in range(d):
                val=rr(1-side,h)
                if min(ranks(val,n))!=val: continue
                assert h not in holes
                holes.add(h)
                F=[1 if h>>i&1 else -1 for i in reversed(range(k))]
                t=rank(1-side,F)
                missing(t,f.word(t),-f.gt(F,D),False)
                changed=True
                break
            if not changed:
                result=certify(n,k,m)
                assert result["i"]!=result["j"] and min(result["i"],result["j"])<=d
                return result
    finally:
        f.s.delete()
'''
(work/"search.py").write_text(src)
sys.path.insert(0,str(work))
from search import H, search, certify, ranks
for n0 in (5,7):
    cs=sorted({min(ranks(t,n0)) for t in range(1<<n0)})
    assert all(H(n0,t)==sum(v>=t for v in cs) for t in range((1<<n0)+1))
# Independently check the symbolic clauses (including both orientations)
# against direct enumeration on a prime length.
n0=7
for k0 in range(n0):
    for side0 in (0,1):
        assert search(n0,k0,side0,5,100000)=="U"
print("small exact checks passed",flush=True)
import json
results={}
start=time.monotonic()
for n in (53,43,47):
    for side in (0,1):
        row=[]
        for k in reversed(range(n)):
            res=search(n,k,side,0.42,350)
            results[f"{n},{k},{side}"]=res
            row.append((k,res))
            if isinstance(res,dict): print("HIT",res,flush=True)
        print("n",n,"bounded side",("left","right")[side],"UNSAT k",sorted(k for k,r in row if r=="U"),
              "unknown",sorted(k for k,r in row if r=="?"),"seconds",round(time.monotonic()-start,1),flush=True)
        (work/"results.json").write_text(json.dumps(results))
```
