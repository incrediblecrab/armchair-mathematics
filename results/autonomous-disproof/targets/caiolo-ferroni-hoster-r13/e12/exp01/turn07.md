```python
from math import factorial, lcm, sqrt, log2, floor
from fractions import Fraction as Q
import time

def stress(n, ranks):
    start = time.monotonic()
    sh = factorial(n).bit_length() + 3*n.bit_length() + 10
    base = 1 << sh
    L = lcm(*range(1,n+1))

    class Node:
        def __init__(self,parent=None,m=None,save=False):
            self.snap = {} if save else None
            self.t = -1
            if parent is None:
                self.rank,self.off,self.aug,self.rows = 0,[],[],[]
            else:
                self.rank = parent.rank+m-1
                self.off,self.aug = parent.off[:],parent.aug[:]
                self.rows = [v[:max(0,self.rank-k)] for k,v in zip(self.off,parent.snap[m])]
            self.own = []
            self.off.append(self.rank)
            self.aug.append(self.own)
            self.rows.append((1,))
        def at(self,t):
            while self.t<t:
                self.t+=1
                if self.t:
                    self.rows=[tuple(a+b for a,b in zip((0,)+v,v+(0,))) if v else ()
                               for v in self.rows]
                if self.snap is not None:
                    self.snap[self.t]=self.rows[:]
                rank=self.rank+self.t
                y=[0]*rank
                for k,aug,row in zip(self.off,self.aug,self.rows):
                    for j,v in enumerate(row[:max(0,rank-k)]):
                        if v: y[k+j]+=v*aug[j]
                u,v=0,0
                H=[0]
                for w in y:
                    u,v=v,w-v-(u<<sh)
                    H.append(v)
                self.own.append(v+(u<<sh) if rank else 1)
                self.h=H
            assert t==self.t
            return self.h

    def unpack(v,d):
        p=[]
        for _ in range(d+1):
            c=v&(base-1)
            if c>=base//2: c-=base
            p.append(c)
            v=(v-c)>>sh
        assert v==0
        return tuple(p)

    def ev(p,t):
        if t is None: return p[-1]
        if not t: return p[0]
        a,b=t.numerator,t.denominator
        k=b.bit_length()-1
        assert b==1<<k
        j=0
        v=p[-1]
        for c in p[-2::-1]:
            j+=k
            v=(c<<j)-a*v
        return v

    def brackets(p,r):
        assert p[0]>0 and p[-1]>0
        for gran in (8,32,128):
            old,sg=Q(0),1
            res=[]
            for e in range(-2*r-4,2*n.bit_length()+8):
                step=Q(2)**e/gran
                for k in range(gran,2*gran):
                    t=k*step
                    v=ev(p,t)
                    if not v: continue
                    newsg=1 if v>0 else -1
                    if newsg!=sg:
                        res.append((old,t,sg))
                    old,sg=t,newsg
                if len(res)==len(p)-1: break
            if len(res)==len(p)-1:
                refined=[]
                for a,b,sg in res:
                    for _ in range(12):
                        m=(a+b)/2
                        v=sg*ev(p,m)
                        if v==0:
                            a=b=m
                            break
                        if v>0: a=m
                        else: b=m
                    refined.append((a,b))
                return refined
        raise ArithmeticError("mesh did not isolate all roots")

    empty=Node(save=True)
    U=empty.at(n)
    one,C,A={},{},{}
    for s in range(1,n-1):
        one[s]=Node(empty,s,True)
        C[s]=one[s].at(n-s)
    for h in range(2,n):
        A[h]=Node(one[h-1],1).at(n-h)
    P={r:[None]+[[] for _ in range(n-2)] for r in ranks}
    for a in range(1,n-1):
        h=n-a
        for b in range(a+1,n):
            q,s=b-a,n-b
            H=A[h] if q==1 else Node(one[s],q).at(a)
            if a==1: assert all(H[r]==C[s][r] for r in ranks)
            for r in ranks:
                v=n*b*h*H[r]-n*q*h*C[s][r]-n*b*s*A[h][r]+q*s*h*U[r]
                P[r][a].append(tuple(c*(L//b) for c in unpack(v,(r-1)//2)))

    for r in ranks:
        d=(r-1)//2
        ps=P.pop(r)
        br=brackets(unpack(U[r],d),r)
        lo=[b for a,b in br[:-1]]
        hi=[a for a,b in br[1:]]
        for it in range(32):
            if any(a>=b for a,b in zip(lo,hi)):
                print("no certified common gap",n,r,it,flush=True)
                break
            sep=[]
            for a,b in zip(lo,hi):
                mid=sqrt(float(a)*float(b))
                scale=Q(2)**(floor(log2(mid))-6)
                t=round(mid/float(scale))*scale
                sep.append(t if a<t<b else (a+b)/2)
            obstruction=None
            bad_raw=set()
            for i,t in enumerate((Q(0),)+tuple(sep)+(None,)):
                sg=1 if t is None else (-1)**i
                for a,row in enumerate(ps[1:],1):
                    vs=[sg*ev(p,t) for p in row]
                    if min(vs)>0: continue
                    bad_raw.update((a,a+j) for j,w in enumerate(vs,1) if w<=0)
                    h=n-a
                    dp,par=[0],[0]
                    for m in range(1,h+1):
                        val,j=min((dp[m-j]+vs[j-1],j) for j in range(1,min(h-1,m)+1))
                        dp.append(val)
                        par.append(j)
                    if dp[h]<=0:
                        parts=[]
                        m=h
                        while m:
                            j=par[m]
                            parts.append(j)
                            m-=j
                        obstruction=tuple(sum(row[j-1][k] for j in parts) for k in range(d+1))
                        print("refining",n,r,i,a,parts,flush=True)
                        break
                if obstruction is not None: break
            if obstruction is None:
                print("certified n,r,d,refinements,raw-weights-not-strict",
                      n,r,d,it,len(bad_raw),"first and last separators",
                      str(sep[0]),str(sep[-1]),"seconds",round(time.monotonic()-start,1),flush=True)
                break
            br=brackets(obstruction,r)
            lo=[max(v,b) for v,(a,b) in zip(lo,br[:-1])]
            hi=[min(v,a) for v,(a,b) in zip(hi,br[1:])]
        else:
            print("refinement limit",n,r,flush=True)

stress(104,(97,98,99,100,101))
```
