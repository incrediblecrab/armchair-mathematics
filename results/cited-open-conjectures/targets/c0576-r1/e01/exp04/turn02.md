```python
from pathlib import Path
src = r'''
from itertools import combinations, product
from collections import Counter, defaultdict
from math import comb, lcm
import numpy as np
from sympy import Matrix

def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6

class Model:
    def __init__(self,R,B):
        E=tuple(range(2*(R+B)))
        def typ(S):
            r=[0,0,0]; b=[0,0,0]
            for i,j in Counter(e//2 for e in S).items():
                (r if i<R else b)[j]+=1
            return r[2],r[1],b[2],b[1]
        def flat(S):
            f,i,g,j=typ(S)
            return (len(S)<=2 or (len(S)==4 and f+g==2 and f>0)
                    or (len(S)==3 and (f+g==0 or g==1 and j==1)))
        def types(k):
            return sorted({typ(S) for S in combinations(E,k) if flat(S)})
        L=types(2); H=types(3)+types(4)
        self.L,self.H=L,H
        alltypes=L+H
        l,h=len(L),len(H)
        def mult(t):
            f,i,g,j=t
            return comb(R,f)*comb(R-f,i)*comb(B,g)*comb(B-g,j)*2**(i+j)
        self.ml=np.array(list(map(mult,L)))
        self.mh=np.array(list(map(mult,H)))
        def rep(t):
            f,i,g,j=t
            return tuple(list(range(2*f))+list(range(2*f,2*(f+i),2))+
                         list(range(2*R,2*(R+g)))+list(range(2*(R+g),2*(R+g+j),2)))
        def linecounts(p,G):
            return [sum(typ(tuple(sorted((p,q))))==t for q in G if q!=p) for t in L]
        self.stars=np.array([linecounts(p,E) for p in (0,2*R)])
        inside=np.array([[sum(typ(S)==t for S in combinations(rep(u),2)) for u in H] for t in L])
        assert not np.any((inside*self.mh)%self.ml[:,None])
        self.inc=(inside*self.mh)//self.ml[:,None]
        self.k=self.inc.sum(axis=1)
        # Each row (w,d) imposes d*h_G >= w.heights for an interval
        # starting at the empty flat or a singleton (both height zero).
        def dual(F,G):
            rem=sorted(set(G)-set(F))
            def group(e):
                return (e//2>=R,(e^1) in F,(e^1) in G)
            keys=sorted(set(map(group,rem)))
            def vec(S): return tuple(sum(group(e)==g for e in S) for g in keys)
            rows=set()
            for size in range(len(F)+1,min(4,len(G)-1)+1):
                for U in combinations(rem,size-len(F)):
                    S=tuple(sorted(F+U))
                    if flat(S):
                        rows.add((vec(U),-1 if size==1 else alltypes.index(typ(S))))
            rows=sorted(rows); m=len(keys); rhs=Matrix(vec(rem)); out=set()
            for J in combinations(rows,m):
                A=Matrix([x for x,t in J]).T
                if A.det()==0: continue
                lam=A.inv()*rhs
                if min(lam)<0: continue
                d=lcm(*(int(v.q) for v in lam))
                w=[0]*(l+h)
                for v,(_,t) in zip(lam,J):
                    if t>=0: w[t]+=int(v*d)
                out.add((tuple(w),d))
            assert out
            return out
        self.local=[]
        for t in H:
            G=rep(t)
            q={(w[:l],d) for w,d in dual((),G)}
            q.update((tuple(linecounts(p,G)),1) for p in G)
            self.local.append((np.array([w for w,d in sorted(q)]),np.array([d for w,d in sorted(q)])))
        top=dual((),E)|dual((0,),E)|dual((2*R,),E)
        for i in range(l):
            w=[0]*l; w[i]=1-int(self.k[i])
            top.add((tuple(w)+tuple(self.inc[i]),1))
        self.top=np.array([w for w,d in sorted(top)])
        self.den=np.array([d for w,d in sorted(top)])
        self.R,self.B=R,B
    def search(self,A):
        l,h=len(self.L),len(self.H); inc=self.inc
        counts=Counter(); by_a=Counter(); zero=Counter(); minima={}
        def record(key,row):
            if key not in minima or row<minima[key]: minima[key]=row
        for bt in product(*(range(1+A//int(g)) for g in self.stars.max(axis=0))):
            b=np.array(bt)
            if np.max(self.stars@b)>A: continue
            c0=np.array([max((w@b+d-1)//d) for w,d in self.local])
            z=np.r_[b,c0]; base=self.top@z
            if np.any(base>A*self.den): continue
            counts['line vectors admitting a nef completion']+=1
            # All coefficients on hyperplane heights in the top tests are
            # nonnegative. Enumerate their increments using exact budgets.
            T=self.top[:,l:]; budget=A*self.den-base
            order=sorted(range(h),key=lambda j:-int(inc[:,j].max()))
            cols=[T[:,j] for j in order]
            active=[np.flatnonzero(col) for col in cols]
            ds=np.zeros(h,dtype=int); cs=[]
            def rec(i,left):
                if i==h:
                    cs.append(c0+ds); return
                col=cols[i]; ix=active[i]; j=order[i]
                for n in range(1+int(np.min(left[ix]//col[ix]))):
                    ds[j]=n; rec(i+1,left-n*col)
                ds[j]=0
            rec(0,budget)
            c=np.array(cs); s=c@inc.T
            lower=np.max((self.top[:,:l]@b+c@T.T+self.den-1)//self.den,axis=1)
            for a in range(1,A+1):
                V=a**3-c**3@self.mh+(-3*b*b*(a-s)+(2-2*self.k)*b**3)@self.ml
                P=C3(a-1)-C3(c)@self.mh+(C2(b)*(1-a+s)+(2-2*self.k)*C3(b+1))@self.ml
                ok=(lower<=a)&(V>0)
                by_a[a]+=int(ok.sum()); zero[a]+=int((ok&(P==0)).sum())
                counts['negative']+=int((ok&(P<0)).sum())
                categories={'all':ok,'nonzero line':ok&bool(max(bt)),
                            'line height >=2':ok&(max(bt)>=2),
                            'line and ordinary triple':ok&bool(max(bt))&(c[:,:sum(2*t[0]+t[1]+2*t[2]+t[3]==3 for t in self.H)].max(axis=1)>0)}
                for key,mask in categories.items():
                    ids=np.flatnonzero(mask)
                    if len(ids):
                        j=ids[np.argmin(P[ids])]
                        record(key,(int(P[j]),a,int(V[j]),bt,tuple(map(int,c[j]))))
        print((self.R,self.B),'A',A,dict(counts),'big by a',sorted(by_a.items()),
              'zeros by a',sorted(zero.items()),'minima (P,a,V,b,c)',minima,flush=True)
'''
p=Path("redblue_kv_exact_300e2cbf.py")
if p.exists():
    assert p.read_text()==src
else:
    with p.open('x') as out: out.write(src)
exec(src)
m=Model(3,3)
print("orbit order (wholeR,singleR,wholeB,singleB):",m.L,m.H,flush=True)
print("L multiplicities, H multiplicities, incident H counts:",m.ml.tolist(),m.mh.tolist(),m.inc.tolist(),flush=True)
print("top interval dual inequalities:",len(m.den),flush=True)
m.search(8)
```
