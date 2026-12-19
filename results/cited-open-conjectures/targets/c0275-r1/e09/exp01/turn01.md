```python
from pathlib import Path
from tempfile import mkdtemp
import runpy

work = Path(mkdtemp(prefix="pappus_flat_audit_"))
module = work / "audit.py"
module.write_text(r'''
from itertools import combinations
from collections import defaultdict, Counter
import numpy as np

def mask(a):
    return sum(1 << i for i in a)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def parity(a):
    return (-1)**sum(x > y for i,x in enumerate(a) for y in a[i+1:])

def val(ch, a):
    return 0 if len(set(a)) != len(a) else parity(a)*ch[tuple(sorted(a))]

def dual(ch,n):
    r = len(next(iter(ch)))
    out = {}
    for a in combinations(range(n), n-r):
        b = tuple(i for i in range(n) if i not in a)
        out[a] = parity(a+b)*ch[b]
    return out

def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))

def meet(a,b,c,d):
    v = cross(cross(a,b),cross(c,d))
    assert v[2]
    return tuple(x*(1 if v[2]>0 else -1) for x in v)

def object_chis():
    A,B,C,D,E,F = [(x,y,1) for x,y in [(0,0),(1,0),(3,0),(0,1),(2,1),(7,1)]]
    X,Y,Z = meet(A,E,B,D),meet(A,F,C,D),meet(B,F,C,E)
    pts = (A,B,C,D,E,F,X,Y,Z)
    p = {}
    for i,j,k in combinations(range(9),3):
        v = sum(x*y for x,y in zip(cross(pts[i],pts[j]),pts[k]))
        p[i,j,k] = (v>0)-(v<0)
    assert p[6,7,8] == 0
    p[6,7,8] = 1
    s = (0,1,2,3,4,5,7,8)
    n = {}
    for a in combinations(range(11),4):
        u = tuple(s[i] for i in a if i<8)
        n[a] = val(p,u) if len(u)==3 else val(p,u+(6,)) if len(u)==2 else 0
    d = dual(n,11)
    ext = dict(d)
    for a in combinations(range(11),6):
        ext[a+(11,)] = next((v for i in range(11) if (v:=val(d,a+(i,)))),0)
    return p,n,dual(ext,12)

def gp(ch,n):
    r = len(next(iter(ch)))
    checks = 0
    for s in combinations(range(n),r-2):
        for a,b,c,d in combinations([i for i in range(n) if i not in s],4):
            def v(i,j): return val(ch,s+(i,j))
            w = (v(a,b)*v(c,d), -v(a,c)*v(b,d), v(a,d)*v(b,c))
            assert not any(w) or min(w)<0<max(w), (s,(a,b,c,d),w)
            checks += 1
    return checks

class OM:
    def __init__(self,ch,n):
        self.n=n
        I=self.I=(1<<n)-1
        r=self.r=len(next(iter(ch)))
        bases=[mask(a) for a,v in ch.items() if v]
        rank=self.rank=[max((s&b).bit_count() for b in bases) for s in range(I+1)]
        for a in bases:
            for b in bases:
                for i in bits(a&~b):
                    assert any(ch[tuple(bits((a^(1<<i))|(1<<j)))] for j in bits(b&~a))
        L=self.L=sorted((s for s in range(I+1)
                         if all(rank[s|1<<i]>rank[s] for i in bits(I^s))),
                        key=lambda s:(s.bit_count(),s))
        self.ix={s:i for i,s in enumerate(L)}
        z=self.z=np.array([[int(h&~k==0) for k in L] for h in L],dtype=np.int64)
        mu=self.mu=np.eye(len(L),dtype=np.int64)
        for i in reversed(range(len(L))):
            mu[i]-=mu[np.flatnonzero(z[i,i+1:])+i+1].sum(axis=0)
        self.T=abs(mu)@z
        rk=np.array([rank[k] for k in L])
        self.sign=1-2*((rk[None,:]-rk[:,None])%2)
        self.Tinv=self.sign*self.T
        eye=np.eye(len(L),dtype=np.int64)
        assert np.array_equal(mu*self.sign,abs(mu))
        assert np.array_equal(self.T@self.Tinv,eye)
        deriv=(mu@z)*rk[None,:]-(mu*rk[None,:])@z
        self.beta=-self.sign*deriv
        coc=set()
        for a in combinations(range(n),r-1):
            v=[val(ch,a+(i,)) for i in range(n)]
            pos=mask(i for i,x in enumerate(v) if x>0)
            neg=mask(i for i,x in enumerate(v) if x<0)
            if pos|neg:
                coc.update([(pos,neg),(neg,pos)])
        self.coc=coc
        faces=self.faces=defaultdict(set)
        tops=self.tops=[]
        for t in range(I+1):
            supports=[p|m for p,m in coc if not (p&~t or m&t)]
            union=0
            for u in supports: union|=u
            if union!=I: continue
            tops.append(t)
            unions={0}
            for u in supports: unions.update([w|u for w in unions])
            for w in unions: faces[I^w].add(t&w)
        assert set(faces)==set(L)
        self.interval_checks=0
        for i,h in enumerate(L):
            for j in np.flatnonzero(z[i]):
                k=L[j]
                assert len({p&k for p in faces[h]})==self.T[i,j],(h,k)
                self.interval_checks+=1

    def entry(self,table,h,k):
        return int(getattr(self,table)[self.ix[h],self.ix[k]])

p,n,m=object_chis()
I=(1<<11)-1
g=1<<11

def build():
    N,M=OM(n,11),OM(m,12)
    assert all(M.rank[s|g]-1==N.rank[s] for s in range(I+1))
    assert all((M.I^(p|a)).bit_count()==4 for p,a in M.coc if p&g)
    feasible=sorted(t&I for t in M.tops if t&g)
    strata={}
    for k in N.L:
        by_top={}
        for t in {v&k for v in feasible}:
            support=0
            for h,pp in N.faces.items():
                w=k&~h
                if any(not ((v^t)&w) for v in pp): support |= w
            by_top[t]=k^support
        strata[k]=by_top
        assert sum(h==k for h in by_top.values())==M.entry("beta",0,k|g)
        for h in N.L:
            if h&~k: continue
            assert sum(v==h for v in by_top.values())==(
                M.entry("beta",0,h|g)*N.entry("T",h,k))
    return N,M,feasible,strata

if __name__=="__main__":
    print("GP checks:",gp(p,9),gp(n,11),gp(m,12),flush=True)
    N,M,F,strata=build()
    print("flats, covectors, topes, tested intervals:",
          [(len(O.L),sum(map(len,O.faces.values())),len(O.tops),O.interval_checks)
           for O in (N,M)])
    print("finite labels ABCDEFYZuvw; g last; feasible/bounded:",
          len(F),sum(h==I for h in strata[I].values()))
    print("full strata (zero mask: number):",sorted(Counter(strata[I].values()).items()))
    print("nonzero entries by rank jump in the inverse column:",
          sorted(Counter((N.rank[I]-N.rank[k],N.entry("Tinv",k,I)) for k in N.L).items()))
''', encoding="ascii")
print("Reusable audit module:", module, flush=True)
runpy.run_path(str(module), run_name="__main__")
```
