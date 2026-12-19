```python
import tempfile, pathlib, sys, shutil
work = pathlib.Path(tempfile.mkdtemp(prefix="g115_"))
print("workspace", work, "compiler", shutil.which("g++"), flush=True)
src = r'''
from functools import lru_cache
from itertools import product, combinations
from math import comb
from collections import defaultdict
p=65537
rho=(0,1,4,6,9)
@lru_cache(None)
def comp(d,n):
    if d<0: return ()
    if n==1: return ((d,),)
    return tuple((i,)+a for i in range(d+1) for a in comp(d-i,n-1))
@lru_cache(None)
def upto(d,n):
    return tuple(a for i in range(d+1) for a in comp(i,n))
@lru_cache(None)
def inc(a,j,k):
    return a[:j]+(a[j]+k,)+a[j+1:] if j<len(a) else a
def forbidden(u,b,c):
    return (u[0]==0 and b[0]+c[0]>0) or (u[1]==0 and b[1]+c[1]>1)
def add(d,key,v):
    a=(d.get(key,0)+v)%p
    if a: d[key]=a
    else: d.pop(key,None)
def rank(rows):
    base={}
    for v in sorted(rows,key=len):
        v=v.copy()
        while v:
            i=min(v)
            if i not in base:
                g=pow(v[i],-1,p)
                base[i]={j:x*g%p for j,x in v.items()}
                break
            a=v[i]
            for j,x in base[i].items(): add(v,j,-a*x)
    return len(base)
class Space:
    def __init__(self,t,H,S,sg,source):
        self.sg=sg
        self.idx={}
        self.keys=[]
        self.bad=[]
        for u in (upto(t-1,5) if source else comp(t,5)):
            for b in (upto(H,4) if source else comp(H,4)):
                for c in (upto(S,4) if source else comp(S,4)):
                    if sg and (b>c or (b==c and sg==-1)): continue
                    self.idx[u,b,c]=len(self.keys)
                    self.keys.append((u,b,c))
                    self.bad.append(forbidden(u,b,c))
    def put(self,v,u,b,c,x):
        if self.sg:
            if b==c and self.sg==-1: return
            if b>c: b,c,x=c,b,x*self.sg
        add(v,self.idx[u,b,c],x)
@lru_cache(None)
def light_exp(alpha):
    return tuple((b,(-1)**sum(b)*prodcomb(alpha,b))
                 for b in product(*(range(i+1) for i in alpha[:4])))
def prodcomb(a,b):
    v=1
    for i,j in zip(a,b): v*=comb(i,j)
    return v
class Block:
    def __init__(self,t,H,S,sg):
        self.t,self.H,self.S,self.sg=t,H,S,sg
        self.D=Space(t,H,S,sg,True)
        self.T=Space(t,H,S,sg,False)
    def U(self,q):
        H,S,t,T=self.H,self.S,self.t,self.T
        out=[]
        for u,b,c in self.D.keys:
            k,h,s=t-sum(u),H-sum(b),S-sum(c)
            v={}
            for j in range(5 if h+s==0 else 4):
                T.put(v,inc(u,j,k),inc(b,j,h),inc(c,j,s),1+q*(rho[j]+11*u[j]))
            out.append(v)
        return out
    def marked(self,q):
        H,S,t,D=self.H,self.S,self.t,self.D
        invF={}
        for u in upto(t-1,5):
            f=1
            for r,i in zip(rho,u): f=f*(1+q*(r+11*i))%p
            invF[u]=pow(f,-1,p)
        for a,beta in product(comp(H,5),comp(S,5)):
            if self.sg and a>beta: continue
            J=[j for j in range(5) if a[j]+beta[j]==0]
            for v in upto(t-1-len(J),5):
                row={}
                for mask in range(1<<len(J)):
                    u=v
                    for i,j in enumerate(J):
                        if mask>>i&1: u=inc(u,j,1)
                    co=(-1)**mask.bit_count()*invF[u]
                    for b,x in light_exp(a):
                        for c,y in light_exp(beta):
                            D.put(row,u,b,c,co*x*y)
                if row: yield row
    def koszul(self,q):
        H,S,t,D=self.H,self.S,self.t,self.D
        slots=list(product(range(1,t),range(H+1),range(S+1)))
        for (k,h,s),(l,g,a) in combinations(slots,2):
            if k+l>t or h+g>H or s+a>S: continue
            for u,b,c in product(comp(t-k-l,5),comp(H-h-g,4),comp(S-s-a,4)):
                row={}
                for j in range(5):
                    w=1+q*(rho[j]+11*u[j])
                    if j<4 or g+a==0:
                        D.put(row,inc(u,j,l),inc(b,j,g),inc(c,j,a),w)
                    if j<4 or h+s==0:
                        D.put(row,inc(u,j,k),inc(b,j,h),inc(c,j,s),-w)
                D.put(row,u,b,c,-11*q*(l-k))
                if row: yield row,not forbidden(u,b,c)
    def check(self,q,full,verify=False):
        U=self.U(q)
        M=list(self.marked(q))
        K=list(self.koszul(q))
        rel=M+[v for v,ok in K]
        if verify:
            for v in rel:
                z={}
                for i,x in v.items():
                    for j,y in U[i].items(): add(z,j,x*y)
                assert not z,(q,v,z)
        bad=self.D.bad
        proj=lambda v:{i:x for i,x in v.items() if bad[i]}
        rm=rank([proj(v) for v in M])
        rp=rank([proj(v) for v in rel])
        ret=[len(U),sum(bad),len(self.T.keys),sum(self.T.bad),rm,rp]
        if full:
            ur=rank(U)
            ul=rank([v for i,v in enumerate(U) if not bad[i]])
            kr=rank(rel)
            simple=rank(M+[v for v,ok in K if ok])-rm
            assert ur+kr==len(U),(ur,kr,len(U))
            assert ul==ur-sum(bad)+rp
            ret += [ur,ul,kr,simple,len(U)-sum(bad)-ul-simple]
        return tuple(ret)
def signs(H,S): return (1,-1) if H==S else (0,)
'''
(work/"slots.py").write_text(src)
sys.path.insert(0,str(work))
import slots
for H in range(3):
    for S in range(H+1):
        for sg in slots.signs(H,S):
            B=slots.Block(3,H,S,sg)
            a=B.check(0,True,True)
            b=B.check(1,False,True)
            print("t3",H,S,sg,"D,F,T,FT,PM,PK,U,UL,K,simpleLegal,gap",a,
                  "PM,PK@1",b[-2:],flush=True)
```
