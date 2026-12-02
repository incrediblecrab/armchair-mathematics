```python
from math import factorial, lcm, sqrt, log2, floor
from fractions import Fraction as Q
import time

# Stress the remaining opening: high rank, especially at or near full dual rank.
# The separators below are proposed by a rational mesh, not a floating-point root solver.
def run(n, ranks):
    start = time.monotonic()
    sh = factorial(n).bit_length() + 3*n.bit_length() + 10
    base = 1 << sh
    L = lcm(*range(1,n+1))

    class N:
        def __init__(self,parent=None,m=None,save=False):
            self.snap = {} if save else None
            self.t = -1
            if parent is None:
                self.rank,self.off,self.aug,self.rows=0,[],[],[]
            else:
                self.rank=parent.rank+m-1
                self.off,self.aug=parent.off[:],parent.aug[:]
                self.rows=[row[:max(0,self.rank-k)] for k,row in zip(self.off,parent.snap[m])]
            self.own=[]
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
                h=self.rank+self.t
                y=[0]*h
                for off,aug,row in zip(self.off,self.aug,self.rows):
                    for i,v in enumerate(row[:max(0,h-off)]):
                        if v: y[off+i]+=aug[i]*v
                u,v=0,0
                H=[0]
                for w in y:
                    u,v=v,w-v-(u<<sh)
                    H.append(v)
                self.own.append(v+(u<<sh) if h else 1)
                self.h=H
            assert self.t==t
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

    B=N(save=True)
    U=B.at(n)
    one,C,A={},{},{}
    for s in range(1,n-1):
        one[s]=N(B,s,True)
        C[s]=one[s].at(n-s)
    for h in range(2,n):
        A[h]=N(one[h-1],1).at(n-h)
    P={r:[None]+[[] for _ in range(n-2)] for r in ranks}
    for a in range(1,n-1):
        h=n-a
        for b in range(a+1,n):
            q,s=b-a,n-b
            H=A[h] if q==1 else N(one[s],q).at(a)
            if a==1: assert all(H[r]==C[s][r] for r in ranks)
            for r in ranks:
                v=n*b*h*H[r]-n*q*h*C[s][r]-n*b*s*A[h][r]+q*s*h*U[r]
                # Entries in one pencil now have the SAME positive scale n*h*L.
                P[r][a].append(tuple(c*(L//b) for c in unpack(v,(r-1)//2)))

    def ev(p,t):
        if t==0: return p[0]
        if t is None: return p[-1]
        a,b=t.numerator,t.denominator
        k=b.bit_length()-1
        assert b==1<<k
        j=0
        v=p[-1]
        for c in p[-2::-1]:
            j+=k
            v=(c<<j)-v*a
        return v

    def brackets(p,r):
        if min(p[0],p[-1])<=0: return None
        for gran in (8,32,128):
            old,sg=None,1
            res=[]
            for e in range(-2*r-4,2*n.bit_length()+8):
                step=Q(2)**e/gran
                for k in range(gran,2*gran):
                    t=k*step
                    v=ev(p,t)
                    if not v: continue
                    if (v>0)!=(sg>0):
                        if old is None: break
                        res.append((old,t))
                        sg=-sg
                    old=t
                if len(res)==len(p)-1: return res
        return None

    def pencil_failure(polys,sep):
        raw=True
        for i,t in enumerate((Q(0),)+tuple(sep)+(None,)):
            sg=1 if t is None else (-1)**i
            for a,row in enumerate(polys[1:],1):
                vs=[sg*ev(p,t) for p in row]
                if min(vs)>0: continue
                raw=False
                h=n-a
                dp,par=[0],[0]
                for m in range(1,h+1):
                    v,j=min((dp[m-j]+vs[j-1],j) for j in range(1,min(h-1,m)+1))
                    dp.append(v)
                    par.append(j)
                if dp[h]<=0:
                    m=h
                    parts=[]
                    while m:
                        j=par[m]
                        parts.append(j)
                        m-=j
                    return raw,(a,parts,t,tuple(sum(row[j-1][k] for j in parts)
                                                 for k in range(len(row[0]))))
        return raw,None

    for r in ranks:
        d=(r-1)//2
        ps=P.pop(r)
        rr=brackets(unpack(U[r],d),r)
        assert rr is not None
        low=[t[1] for t in rr[:-1]]
        hi=[t[0] for t in rr[1:]]
        for it in range(24):
            if any(a>=b for a,b in zip(low,hi)):
                print("inconclusive mesh overlap",n,r,flush=True)
                break
            sep=[]
            for a,b in zip(low,hi):
                mid=sqrt(float(a)*float(b))
                scale=Q(2)**(floor(log2(mid))-6)
                t=round(mid/float(scale))*scale
                if not a<t<b: t=(a+b)/2
                sep.append(t)
            raw,ob=pencil_failure(ps,sep)
            if ob is None:
                print("certified (n,r,degree,refinements,raw,first separator,last separator,seconds)",
                      n,r,d,it,raw,str(sep[0]),str(sep[-1]),round(time.monotonic()-start,1),flush=True)
                break
            a,parts,t,p=ob
            br=brackets(p,r)
            if br is None:
                print("inconclusive pencil",n,r,a,parts,str(t),flush=True)
                break
            low=[max(v,j[1]) for v,j in zip(low,br[:-1])]
            hi=[min(v,j[0]) for v,j in zip(hi,br[1:])]
        else:
            print("inconclusive refinements",n,r,flush=True)

for n,ranks in [(56,(39,47,51,52,53)),(80,(61,74,75,76,77)),(104,(100,101))]:
    run(n,ranks)
```
