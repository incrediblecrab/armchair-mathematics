```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="fourclass_"))
print("workspace", work, flush=True)
src = r'''
from itertools import product
from math import comb, prod, gcd
from functools import reduce
from collections import Counter

class Engine:
    def __init__(self, cap=4):
        V = self.V = sorted(product(range(cap+1), repeat=4), key=sum)
        ix = {v:i for i,v in enumerate(V)}
        self.N = 4*cap
        self.sz = list(map(sum,V))
        self.anch, self.splits, self.mode, self.tails = [], [], [], []
        for v in V:
            n=sum(v)
            a=next((i for i in range(4) if v[i]),0)
            anc=[]; spl=[]
            for u in product(*(range(t+1) for t in v)):
                if not any(u) or u==v: continue
                w=tuple(t-j for t,j in zip(v,u))
                c=prod(comb(t,j) for t,j in zip(v,u))
                spl.append((ix[u],ix[w],c))
                if u[a]: anc.append((ix[u],ix[w],c*u[a]//v[a]))
            self.anch.append(anc); self.splits.append(spl)
            hasedge=any(v[j]*v[j+1] for j in range(3))
            isolated=[j for j in range(4) if v[j] and
                      not (j>0 and v[j-1]) and not (j<3 and v[j+1])]
            mode=0 if not hasedge else 1 if not isolated else 2
            self.mode.append(mode)
            tails=[]
            if mode==2:
                assert len(isolated)==1
                j=isolated[0]
                for h in range(1,v[j]+1):
                    t=tuple(h if i==j else 0 for i in range(4))
                    w=tuple(z-b for z,b in zip(v,t))
                    tails.append((ix[t],ix[w],comb(v[j],h),h))
            self.tails.append(tails)

    def palette_step(self, old, q, inverse, mask):
        # Rows are sums over connected phase assignments in k available colors.
        K=self.N+1
        Y=[[0]*K]; new=[[0]*K]
        source=new if inverse else old
        diff={}
        for i in range(1,len(old)):
            s=[0]*K
            for u,w,c in self.anch[i]:
                s=[a+c*b*d for a,b,d in zip(s,source[u],Y[w])]
            s=[(q*a)&mask for a in s]  # assemblies with at least two children
            mode=self.mode[i]
            if mode==0:
                proper=[k*s[1] for k in range(K)]
            elif mode==1:
                proper=s
            else:
                proper=s.copy()
                for t,w,c,h in self.tails[i]:
                    # Tail-only children may use only phases present on the core.
                    for p,delta in enumerate(diff[t],1):
                        z=c*delta*(-1)**p
                        if z:
                            for k in range(p,K):
                                proper[k]+=comb(k,p)*z*Y[w][k-p]
            sg=-1 if inverse else 1
            new.append([(a+sg*b)&mask for a,b in zip(old[i],proper)])
            Y.append([(a+b)&mask for a,b in zip(source[i],s)])
            if sum(bool(t) for t in self.V[i])==1:
                v=[q*t for t in Y[i][:self.sz[i]+1]]
                ds=[]
                while len(v)>1:
                    v=[(b-a)&mask for a,b in zip(v,v[1:])]
                    ds.append(v[0])
                diff[i]=ds
        return new

    def zero_step(self, old, b, q, inverse, mask):
        # e[v][k]: k nonzero blocks, each modulo independent phase rotation.
        e=[[1]]; new=[[1]]
        source=new if inverse else old
        for i in range(1,len(b)):
            n=self.sz[i]
            a=[0]*(n+1); a[1]=b[i]
            for u,w,c in self.anch[i]:
                z=c*b[u]
                for k,entry in enumerate(e[w][1:],2):
                    a[k]+=z*entry
            a=[x&mask for x in a]; e.append(a)
            f=a.copy()  # zero set empty
            for u,w,c in self.splits[i]:
                z=c*source[u][-1]
                for k,entry in enumerate(e[w][1:],1):
                    f[k]+=z*entry
            # k free blocks give original rank n-k. The truncation top occurs once.
            t=0; row=[0]
            for r in range(1,n+1):
                t=(q*(t+f[n-r+1]))&mask
                row.append((old[i][r]+(-t if inverse else t))&mask)
            new.append(row)
        return new

    def compute(self, gains, W=192, rmax=14, verbose=True):
        N=self.N
        assert (1<<(W-rmax)) > (N+max(gains)*comb(N,2))**rmax
        D=(rmax-1)//2; X=1<<W
        V=self.V
        B=[list(range(N+1)) if n==1 else [0]*(N+1) for n in self.sz]
        U={m:[[1] if n==0 else [0]*(n+1) for n in self.sz] for m in gains}
        H={m:[[0]*(min(n,rmax)+1) for n in self.sz] for m in gains}
        for j in range(D+1):
            bits=W*(D+1-j); mod=1<<bits; mask=mod-1
            extra=max((m&-m).bit_length()-1 for m in gains)
            bm=(mod<<extra)-1
            for q,inv in ((-1,True),(-X,False)):
                newB=self.palette_step(B,q,inv,bm)
                bs=newB if inv else B
                for m in gains:
                    tw=m&-m
                    oddinv=pow(m//tw,-1,mod)
                    b=[0]
                    for i,n in enumerate(self.sz[1:],1):
                        if m<=N:
                            val=bs[i][m]
                        else:
                            # Lagrange evaluation on 0,...,n, with integer weights.
                            val=sum((-1)**(n-k)*comb(m,k)*comb(m-k-1,n-k)*bs[i][k]
                                    for k in range(n+1))
                        val &= bm
                        assert val%tw==0
                        b.append((val//tw*oddinv)&mask)
                    U[m]=self.zero_step(U[m],b,q,inv,mask)
                B=newB
            # K=Z(-x)^(-1) Z(-1).  H=(1-x) sum_{j>=0} x^j K^(-j-1).
            for m in gains:
                for i,n in enumerate(self.sz):
                    for r in range(1,min(n,rmax)+1):
                        H[m][i][r]+=((1-X)*U[m][i][r])<<(W*j)
            if verbose: print("kernel power",j+1,"of",D+1,flush=True)
        ans={}
        for m in gains:
            for i,v in enumerate(V):
                for r in range(1,min(sum(v),rmax)+1):
                    R=r-1
                    h=[(H[m][i][r]>>(W*k))&(X-1) for k in range(R//2+1)]
                    g=[]
                    for k,hk in enumerate(h):
                        g.append(hk-sum(t*comb(R-2*j,k-j) for j,t in enumerate(g)))
                    ans[v,m,r]=tuple(g)
        return ans

def primitive(f):
    while f and not f[-1]: f.pop()
    if not f: return []
    d=reduce(gcd,f)
    return [t//abs(d) for t in f]

def sturm(f):
    f=primitive(list(f))
    seq=[f,primitive([i*f[i] for i in range(1,len(f))])]
    while seq[-1]:
        a=seq[-2][:]; b=seq[-1]
        while len(a)>=len(b):
            shift=len(a)-len(b)
            c=a[-1] * (1 if b[-1]>0 else -1)
            a=[abs(b[-1])*t for t in a]
            for j,t in enumerate(b): a[j+shift]-=c*t
            a=primitive(a)
        seq.append([-t for t in a])
    seq.pop()
    if len(seq[-1])!=1:
        import sympy as sp
        z=sp.Symbol("z")
        p=sp.Poly.from_list(f[::-1],z).sqf_part()
        return sturm([int(t) for t in reversed(p.all_coeffs())])
    def variations(vals):
        vals=[x>0 for x in vals if x]
        return sum(a!=b for a,b in zip(vals,vals[1:]))
    return (len(f)-1,variations([s[-1]*(-1)**(len(s)-1) for s in seq]),
            variations([s[0] for s in seq]))
'''
(work/"gain.py").write_text(src)
ns={}
exec(src,ns)
E=ns["Engine"]()
ans=E.compute((1,2,3,4,8,32))
from math import comb
from collections import Counter
import json
for n,expected in [(3,[6,18]),(4,[24,154]),(5,[120,1440,3000]),(6,[720,15098,56118])]:
    for v in E.V:
        if sum(v)==n:
            g=ans[v,1,n]
            assert [sum(g[j]*comb(n-1-2*j,k-j) for j in range(k+1))
                    for k in range(len(expected))]==expected,(v,g)
hist=Counter(); bad=[]; records=[]
for (v,m,r),g in ans.items():
    if min(v)==0 or m==1 or r<7: continue
    assert g==ans[v[::-1],m,r]
    s=ns["sturm"](g)
    hist[(r,s)]+=1
    if not (g[0]>0 and s[1]-s[2]==s[0]): bad.append((v,m,r,g,s))
    records.append((v,m,r,g))
(work/"grid.json").write_text(json.dumps(records))
print("ordered grid count",len(records),"Sturm histogram (rank,(square-free degree,V(-inf),V(0)))",sorted(hist.items()))
print("failures",len(bad),bad[:3])
for v,m,r in [((1,2,3,1),2,7),((2,3,4,1),8,9),((4,4,4,4),32,14)]:
    g=ans[v,m,r]
    print("checkpoint",v,m,r,g,ns["sturm"](g))
```
